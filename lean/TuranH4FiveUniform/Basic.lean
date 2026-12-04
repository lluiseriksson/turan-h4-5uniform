/-
  TuranH4FiveUniform.Basic
  Zero-dependency Lean 4.31.0 foundations for the N = 7 Flag-Algebra Upper Bound
  on pi(H_4^5) and 3-Fold Covering Designs C_3(n, n-5, n-6) = T_3(n, 6, 5).

  Complete kernel-checked proofs with standard Lean 4 foundations only.
-/

namespace TuranH4FiveUniform

/-! ## 1. Exact Sum-of-Squares / Gram PSD-by-Construction -/

def dotInt : List Int → List Int → Int
  | [], _ => 0
  | _, [] => 0
  | a :: as, b :: bs => a * b + dotInt as bs

def gramQuadForm (G : List (List Int)) (x : List Int) : Int :=
  G.foldl (fun acc row => acc + (dotInt row x) * (dotInt row x)) 0

theorem int_sq_nonneg (a : Int) : 0 ≤ a * a := by
  by_cases h : 0 ≤ a
  · exact Int.mul_nonneg h h
  · have hneg : 0 ≤ -a := by omega
    have hmul : 0 ≤ (-a) * (-a) := Int.mul_nonneg hneg hneg
    have heq : (-a) * (-a) = a * a := Int.neg_mul_neg a a
    omega

theorem foldl_add_nonneg {α : Type} (f : α → Int) (hf : ∀ a, 0 ≤ f a) :
    ∀ (xs : List α) (init : Int), 0 ≤ init → 0 ≤ xs.foldl (fun acc a => acc + f a) init
  | [], _, hinit => hinit
  | a :: as, init, hinit => by
    simp only [List.foldl_cons]
    exact foldl_add_nonneg f hf as (init + f a) (Int.add_nonneg hinit (hf a))

/-- Every integer Gram matrix G^T G is positive semidefinite over Z. -/
theorem gramQuadForm_nonneg (G : List (List Int)) (x : List Int) :
    0 ≤ gramQuadForm G x := by
  unfold gramQuadForm
  exact foldl_add_nonneg (fun row => (dotInt row x) * (dotInt row x))
    (fun row => int_sq_nonneg (dotInt row x)) G 0 (by decide)

/-- Every group-averaged integer Gram sum sum_{g in S_5} (P_g x)^T G^T G (P_g x) is PSD over Z. -/
def symmGramQuadForm (G : List (List Int)) (perms : List (List Int → List Int)) (x : List Int) : Int :=
  perms.foldl (fun acc act => acc + gramQuadForm G (act x)) 0

theorem symmGramQuadForm_nonneg (G : List (List Int)) (perms : List (List Int → List Int)) (x : List Int) :
    0 ≤ symmGramQuadForm G perms x := by
  unfold symmGramQuadForm
  exact foldl_add_nonneg (fun act => gramQuadForm G (act x))
    (fun act => gramQuadForm_nonneg G (act x)) perms 0 (by decide)

/-! ## 2. Exact Finite-n Overlap-to-Disjoint Identity for Block (5, 6) -/

/-- Exact finite-n identity: (n - 5) * S_all = (n - 6) * S_disj + S_ov,
    so S_all >= 0 and S_ov <= K56 imply -(n - 6) * S_disj <= K56, i.e., -S_disj <= K56 / (n - 6). -/
theorem finite_n_disj_lower_bound (n : Nat) (S_all S_disj S_ov K56 : Int)
    (h_id : ((n - 5 : Nat) : Int) * S_all = ((n - 6 : Nat) : Int) * S_disj + S_ov)
    (h_psd : 0 ≤ S_all)
    (h_ov : S_ov ≤ K56) :
    -(((n - 6 : Nat) : Int) * S_disj) ≤ K56 := by
  have hpos : (0 : Int) ≤ ((n - 5 : Nat) : Int) := Int.natCast_nonneg (n - 5)
  have hmul : (0 : Int) ≤ ((n - 5 : Nat) : Int) * S_all := Int.mul_nonneg hpos h_psd
  omega

/-- Single-term finite-n density bound: if D + S_disj <= U and -S_disj <= K56 / (n - 6)
    (in cleared integer form), then D <= U + K56 / (n - 6). -/
theorem single_term_envelope_of_bound (n : Nat) (hn : n ≥ 7)
    (D_num D_den S_disj_num S_disj_den U_num U_den K56_num K56_den : Int)
    (hD : 0 < D_den) (hS : 0 < S_disj_den) (hU : 0 < U_den) (hK : 0 < K56_den)
    (h_avg : (D_num * S_disj_den + S_disj_num * D_den) * U_den ≤ U_num * (D_den * S_disj_den))
    (h_ov : -(((n - 6 : Nat) : Int) * S_disj_num) * K56_den ≤ K56_num * S_disj_den) :
    D_num * (U_den * K56_den * ((n - 6 : Nat) : Int)) ≤
      (U_num * K56_den * ((n - 6 : Nat) : Int) + K56_num * U_den) * D_den := by
  let m : Int := ((n - 6 : Nat) : Int)
  have hm : 0 < m := by change (0 : Int) < ((n - 6 : Nat) : Int); omega
  have h1 : (D_num * S_disj_den + S_disj_num * D_den) * U_den * (K56_den * m) ≤
            U_num * (D_den * S_disj_den) * (K56_den * m) :=
    Int.mul_le_mul_of_nonneg_right h_avg (Int.le_of_lt (Int.mul_pos hK hm))
  have h2 : (-(m * S_disj_num) * K56_den) * (D_den * U_den) ≤
            (K56_num * S_disj_den) * (D_den * U_den) :=
    Int.mul_le_mul_of_nonneg_right h_ov (Int.le_of_lt (Int.mul_pos hD hU))
  have hsum := Int.add_le_add h1 h2
  have hL :
      (D_num * S_disj_den + S_disj_num * D_den) * U_den * (K56_den * m) +
      (-(m * S_disj_num) * K56_den) * (D_den * U_den) =
      (D_num * (U_den * K56_den * m)) * S_disj_den := by
    have p1 : (D_num * S_disj_den + S_disj_num * D_den) * U_den * (K56_den * m) =
              D_num * S_disj_den * U_den * (K56_den * m) +
              S_disj_num * D_den * U_den * (K56_den * m) := by
      rw [Int.add_mul, Int.add_mul]
    have p2 : (-(m * S_disj_num) * K56_den) * (D_den * U_den) =
              -(S_disj_num * D_den * U_den * (K56_den * m)) := by
      rw [Int.neg_mul, Int.neg_mul]
      congr 1
      calc m * S_disj_num * K56_den * (D_den * U_den)
          = (S_disj_num * (m * K56_den)) * (D_den * U_den) := by
              rw [Int.mul_comm m S_disj_num, Int.mul_assoc S_disj_num m K56_den]
        _ = (S_disj_num * (K56_den * m)) * (D_den * U_den) := by
              rw [Int.mul_comm m K56_den]
        _ = S_disj_num * ((D_den * U_den) * (K56_den * m)) := by
              rw [Int.mul_assoc, Int.mul_comm (K56_den * m) (D_den * U_den)]
        _ = S_disj_num * D_den * U_den * (K56_den * m) := by
              rw [← Int.mul_assoc S_disj_num (D_den * U_den) (K56_den * m),
                  ← Int.mul_assoc S_disj_num D_den U_den]
    have p3 : D_num * S_disj_den * U_den * (K56_den * m) =
              (D_num * (U_den * K56_den * m)) * S_disj_den := by
      calc D_num * S_disj_den * U_den * (K56_den * m)
          = D_num * (U_den * S_disj_den) * (K56_den * m) := by
              rw [Int.mul_assoc D_num S_disj_den U_den, Int.mul_comm S_disj_den U_den]
        _ = (D_num * U_den) * S_disj_den * (K56_den * m) := by
              rw [← Int.mul_assoc D_num U_den S_disj_den]
        _ = (D_num * U_den) * (K56_den * m) * S_disj_den := by
              rw [Int.mul_assoc (D_num * U_den) S_disj_den (K56_den * m),
                  Int.mul_comm S_disj_den (K56_den * m), ← Int.mul_assoc]
        _ = (D_num * (U_den * K56_den * m)) * S_disj_den := by
              rw [Int.mul_assoc D_num U_den (K56_den * m), ← Int.mul_assoc U_den K56_den m]
    rw [p1, p2, p3, Int.add_assoc, Int.add_right_neg, Int.add_zero]
  have hR :
      U_num * (D_den * S_disj_den) * (K56_den * m) +
      (K56_num * S_disj_den) * (D_den * U_den) =
      ((U_num * K56_den * m + K56_num * U_den) * D_den) * S_disj_den := by
    have q1 : U_num * (D_den * S_disj_den) * (K56_den * m) =
              ((U_num * K56_den * m) * D_den) * S_disj_den := by
      calc U_num * (D_den * S_disj_den) * (K56_den * m)
          = (U_num * D_den) * ((K56_den * m) * S_disj_den) := by
              rw [← Int.mul_assoc U_num D_den S_disj_den, Int.mul_assoc (U_num * D_den) S_disj_den (K56_den * m),
                  Int.mul_comm S_disj_den (K56_den * m)]
        _ = ((U_num * D_den) * (K56_den * m)) * S_disj_den := by rw [← Int.mul_assoc]
        _ = ((U_num * K56_den * m) * D_den) * S_disj_den := by
              congr 1
              rw [Int.mul_assoc U_num D_den (K56_den * m), Int.mul_comm D_den (K56_den * m),
                  ← Int.mul_assoc U_num (K56_den * m) D_den, ← Int.mul_assoc U_num K56_den m]
    have q2 : (K56_num * S_disj_den) * (D_den * U_den) =
              ((K56_num * U_den) * D_den) * S_disj_den := by
      calc (K56_num * S_disj_den) * (D_den * U_den)
          = K56_num * ((D_den * U_den) * S_disj_den) := by
              rw [Int.mul_assoc, Int.mul_comm S_disj_den (D_den * U_den)]
        _ = (K56_num * (U_den * D_den)) * S_disj_den := by
              rw [Int.mul_comm D_den U_den, ← Int.mul_assoc]
        _ = ((K56_num * U_den) * D_den) * S_disj_den := by rw [← Int.mul_assoc K56_num U_den D_den]
    rw [q1, q2, ← Int.add_mul, ← Int.add_mul]
  rw [hL, hR] at hsum
  exact Int.le_of_mul_le_mul_right hsum hS

/-! ## 3. Exact Binomial C(n, 5) and 3-Fold Covering KNS / Schonheim Recurrence -/

def falling5 (n : Nat) : Nat :=
  n * (n - 1) * (n - 2) * (n - 3) * (n - 4)

def choose5 (n : Nat) : Nat :=
  falling5 n / 120

theorem falling5_div_120 (n : Nat) : falling5 n % 120 = 0 := by
  have hmod : ∀ r, r < 120 → (r * (r + 1) * (r + 2) * (r + 3) * (r + 4)) % 120 = 0 := by decide
  by_cases h4 : n < 5
  · match n with
    | 0 | 1 | 2 | 3 | 4 => decide
  · have h5 : n ≥ 5 := by omega
    let m := n - 4
    have hm : falling5 n = m * (m + 1) * (m + 2) * (m + 3) * (m + 4) := by
      unfold falling5
      have e0 : n = m + 4 := by omega
      have e1 : n - 1 = m + 3 := by omega
      have e2 : n - 2 = m + 2 := by omega
      have e3 : n - 3 = m + 1 := by omega
      have e4 : n - 4 = m := by omega
      rw [e1, e2, e3, e4, e0]
      calc (m + 4) * (m + 3) * (m + 2) * (m + 1) * m
          = m * ((m + 1) * ((m + 2) * ((m + 3) * (m + 4)))) := by
              rw [Nat.mul_comm _ m, Nat.mul_comm _ (m + 1), Nat.mul_comm _ (m + 2), Nat.mul_comm (m + 4) (m + 3)]
        _ = m * (m + 1) * (m + 2) * (m + 3) * (m + 4) := by
              rw [← Nat.mul_assoc, ← Nat.mul_assoc, ← Nat.mul_assoc]
    rw [hm]
    have hrem := hmod (m % 120) (Nat.mod_lt m (by decide))
    have step : (m * (m + 1) * (m + 2) * (m + 3) * (m + 4)) % 120 =
                ((m % 120) * (m % 120 + 1) * (m % 120 + 2) * (m % 120 + 3) * (m % 120 + 4)) % 120 := by
      simp only [Nat.mul_mod, Nat.add_mod, Nat.mod_mod]
    rw [step, hrem]

theorem choose5_mul_120 (n : Nat) : choose5 n * 120 = falling5 n := by
  unfold choose5
  have h := falling5_div_120 n
  have hd := Nat.div_add_mod (falling5 n) 120
  rw [h, Nat.add_zero, Nat.mul_comm] at hd
  exact hd

theorem choose5_step (n : Nat) (hn : n ≥ 5) :
    choose5 (n + 1) * (n - 4) = (n + 1) * choose5 n := by
  have h1 : choose5 (n + 1) * (n - 4) * 120 = falling5 (n + 1) * (n - 4) := by
    rw [Nat.mul_assoc, Nat.mul_comm (n - 4) 120, ← Nat.mul_assoc, choose5_mul_120]
  have h2 : (n + 1) * choose5 n * 120 = (n + 1) * falling5 n := by
    rw [Nat.mul_assoc, choose5_mul_120]
  have h3 : falling5 (n + 1) * (n - 4) = (n + 1) * falling5 n := by
    unfold falling5
    have e1 : n + 1 - 1 = n := by omega
    have e2 : n + 1 - 2 = n - 1 := by omega
    have e3 : n + 1 - 3 = n - 2 := by omega
    have e4 : n + 1 - 4 = n - 3 := by omega
    rw [e1, e2, e3, e4]
    rw [Nat.mul_assoc (n + 1) n, Nat.mul_assoc (n + 1) (n * (n - 1)),
        Nat.mul_assoc (n + 1) (n * (n - 1) * (n - 2)),
        Nat.mul_assoc (n + 1) (n * (n - 1) * (n - 2) * (n - 3))]
  have h4 : choose5 (n + 1) * (n - 4) * 120 = (n + 1) * choose5 n * 120 := by
    rw [h1, h2, h3]
  exact Nat.eq_of_mul_eq_mul_right (by decide : 0 < 120) h4

/-- Iterated KNS / Schonheim lower bound for 3-fold covering designs T_3(n, 6, 5) = C_3(n, n-5, n-6),
    initialized at the exact value T_3(8, 6, 5) = C(8, 5) - ex(8, H_4^5) = 56 - 26 = 30. -/
def knsT3 : Nat → Nat
  | 0 => 30
  | n + 1 =>
    if n + 1 ≤ 8 then 30
    else let prev := knsT3 n
         ((n + 1) * prev + (n - 5)) / (n - 4)

theorem knsT3_step_eq (n : Nat) (hn : n ≥ 8) :
    knsT3 (n + 1) = ((n + 1) * knsT3 n + (n - 5)) / (n - 4) := by
  conv => lhs; unfold knsT3
  have hnot : ¬(n + 1 ≤ 8) := by omega
  simp only [hnot, ↓reduceIte]

theorem knsT3_step_upper (n : Nat) (hn : n ≥ 8) :
    knsT3 (n + 1) * (n - 4) ≤ (n + 1) * knsT3 n + (n - 5) := by
  rw [knsT3_step_eq n hn, Nat.mul_comm]
  exact Nat.mul_div_le _ _

/-- Exact shifted-ratio monotonicity: (4 * knsT3(n+1) + n - 3) * (n - 4) <= (n + 1) * (4 * knsT3(n) + n - 4). -/
theorem knsT3_shifted_step (n : Nat) (hn : n ≥ 8) :
    (4 * knsT3 (n + 1) + (n - 3)) * (n - 4) ≤ (n + 1) * (4 * knsT3 n + (n - 4)) := by
  have h1 := knsT3_step_upper n hn
  have h4 := Nat.mul_le_mul_left 4 h1
  have hL : (4 * knsT3 (n + 1) + (n - 3)) * (n - 4) =
            4 * (knsT3 (n + 1) * (n - 4)) + (n - 3) * (n - 4) := by
    rw [Nat.add_mul, Nat.mul_assoc]
  have hR : (n + 1) * (4 * knsT3 n + (n - 4)) =
            4 * ((n + 1) * knsT3 n) + (n + 1) * (n - 4) := by
    rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm (n + 1) 4, Nat.mul_assoc]
  have hquad : 4 * (n - 5) + (n - 3) * (n - 4) ≤ (n + 1) * (n - 4) := by
    have hsplit : (n + 1) * (n - 4) = (n - 3) * (n - 4) + 4 * (n - 4) := by
      have heq : n + 1 = (n - 3) + 4 := by omega
      rw [heq, Nat.add_mul]
    rw [hsplit]
    omega
  rw [hL, hR]
  rw [Nat.mul_add] at h4
  omega

/-- Universal all-n KNS_3 upper bound from any base n0 >= 8. -/
theorem knsT3_all_n_upper_aux (n0 A B : Nat) (hn0 : n0 ≥ 8)
    (hbase : (4 * knsT3 n0 + (n0 - 4)) * B ≤ A * choose5 n0) :
    ∀ d, (4 * knsT3 (n0 + d) + (n0 + d - 4)) * B ≤ A * choose5 (n0 + d)
  | 0 => by simpa using hbase
  | d + 1 => by
    have ih := knsT3_all_n_upper_aux n0 A B hn0 hbase d
    let k := n0 + d
    have hk8 : k ≥ 8 := by omega
    have hpos : 0 < k - 4 := by omega
    have h1 := Nat.mul_le_mul_right B (knsT3_shifted_step k hk8)
    have h2 := Nat.mul_le_mul_left (k + 1) ih
    have hL : (4 * knsT3 (k + 1) + (k - 3)) * B * (k - 4) =
              (4 * knsT3 (k + 1) + (k - 3)) * (k - 4) * B := by
      rw [Nat.mul_assoc, Nat.mul_comm B (k - 4), ← Nat.mul_assoc]
    have hM : (k + 1) * (4 * knsT3 k + (k - 4)) * B =
              (k + 1) * ((4 * knsT3 k + (k - 4)) * B) := Nat.mul_assoc _ _ _
    have hR : (k + 1) * (A * choose5 k) = A * choose5 (k + 1) * (k - 4) := by
      have hc := choose5_step k (by omega)
      calc (k + 1) * (A * choose5 k) = A * ((k + 1) * choose5 k) := by
            rw [← Nat.mul_assoc, Nat.mul_comm (k + 1) A, Nat.mul_assoc]
        _ = A * (choose5 (k + 1) * (k - 4)) := by rw [hc]
        _ = A * choose5 (k + 1) * (k - 4) := by rw [← Nat.mul_assoc]
    have hcomb : (4 * knsT3 (k + 1) + (k - 3)) * B * (k - 4) ≤ A * choose5 (k + 1) * (k - 4) := by
      rw [hL]
      calc (4 * knsT3 (k + 1) + (k - 3)) * (k - 4) * B
          ≤ (k + 1) * (4 * knsT3 k + (k - 4)) * B := h1
        _ = (k + 1) * ((4 * knsT3 k + (k - 4)) * B) := hM
        _ ≤ (k + 1) * (A * choose5 k) := h2
        _ = A * choose5 (k + 1) * (k - 4) := hR
    have hres := Nat.le_of_mul_le_mul_right hcomb hpos
    have ek1 : n0 + (d + 1) = k + 1 := by omega
    have ek2 : k + 1 - 4 = k - 3 := by omega
    rw [ek1, ek2]
    exact hres

theorem knsT3_all_n_upper (n0 A B : Nat) (hn0 : n0 ≥ 8)
    (hbase : (4 * knsT3 n0 + (n0 - 4)) * B ≤ A * choose5 n0) :
    ∀ n, n ≥ n0 → (4 * knsT3 n + (n - 4)) * B ≤ A * choose5 n := by
  intro n hn
  have h := knsT3_all_n_upper_aux n0 A B hn0 hbase (n - n0)
  have heq : n0 + (n - n0) = n := by omega
  rw [heq] at h
  exact h

/-- Linear single-pass checker for finite range domination over knsT3. -/
def checkKns3Dom (ourFn : Nat → Nat) : Nat → Nat → Nat → Bool
  | _, _, 0 => true
  | n, curKns, steps + 1 =>
    decide (ourFn n > curKns) &&
    checkKns3Dom ourFn (n + 1) (((n + 1) * curKns + (n - 5)) / (n - 4)) steps

theorem checkKns3Dom_sound (ourFn : Nat → Nat) :
    ∀ (n curKns steps : Nat), n ≥ 8 → curKns = knsT3 n →
      checkKns3Dom ourFn n curKns steps = true →
      ∀ m, n ≤ m → m < n + steps → ourFn m > knsT3 m := by
  intro n curKns steps
  induction steps generalizing n curKns with
  | zero => intro _ _ _ m hlo hhi; omega
  | succ s ih =>
    intro hn hcur hchk m hlo hhi
    simp only [checkKns3Dom, Bool.and_eq_true, decide_eq_true_eq] at hchk
    obtain ⟨hhead, htail⟩ := hchk
    by_cases hm : m = n
    · subst hm; rw [← hcur]; exact hhead
    · have hnext : ((n + 1) * curKns + (n - 5)) / (n - 4) = knsT3 (n + 1) := by
        rw [hcur, knsT3_step_eq n hn]
      exact ih (n + 1) (((n + 1) * curKns + (n - 5)) / (n - 4)) (by omega) hnext htail m (by omega) (by omega)

end TuranH4FiveUniform
