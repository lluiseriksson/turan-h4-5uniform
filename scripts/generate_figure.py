"""
Generate publication-grade 2-panel vector PDF figure for Cycle 22 (H_4^5):
  figures/turan_h4_5_bounds.pdf (relative to repository root)
Panel (a): Single-term finite-n upper envelope ex(n, H_4^5)/C(n,5) <= 9,744,221/25,000,000 + 6,947/(10,000*(n-6))
           versus Sidorenko (1982) 2/5, Markstrom-Thomassen (2021) Cor. 3.9, and KNS from T_3(8,6,5)=30.
Panel (b): Asymptotic bounds on pi(H_4^5) and 3-fold covering density t_3(6,5) = 1 - pi(H_4^5).
"""
import math
import os
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.ticker import FixedLocator, FixedFormatter

plt.rcParams.update({
    "font.family": "serif",
    "font.size": 9.5,
    "axes.titlesize": 10.5,
    "axes.labelsize": 9.5,
    "legend.fontsize": 7.6,
    "xtick.labelsize": 8.5,
    "ytick.labelsize": 8.5,
    "axes.linewidth": 0.8,
    "pdf.fonttype": 42,
    "ps.fonttype": 42,
})

U_cert = 9744221 / 25000000
K56 = 6947 / 10000

# Exact KNS sequence from T_3(8, 6, 5) = 30
T3_kns = {6: 3, 7: 11, 8: 30}
for n in range(9, 1001):
    T3_kns[n] = (n * T3_kns[n - 1] + (n - 6)) // (n - 5)

ns = np.array(sorted(set(list(range(10, 101)) + list(range(100, 1001, 5)) + [17, 74, 500, 1000])))
kns_pi = np.array([1.0 - T3_kns[int(n)] / math.comb(int(n), 5) for n in ns])
mt_pi = np.array([min(0.55, (2.0 / 5.0) * (int(n) ** 5) / (120.0 * math.comb(int(n), 5))) for n in ns])
env_pi = np.array([U_cert + K56 / (int(n) - 6) for n in ns])

fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.0, 4.2), dpi=300)
fig.subplots_adjust(wspace=0.40, left=0.072, right=0.985, top=0.89, bottom=0.15)

# Panel (a)
ax1.plot(ns, mt_pi, color="#8c8c8c", ls=":", lw=1.3, label="Markström–Thomassen (2021) Cor. 3.9")
ax1.plot(ns, kns_pi, color="#d95f02", lw=1.6, ls="--", label="KNS/Schönheim from $T_3(8,6,5)=30$")
ax1.axhline(0.40, color="#7570b3", ls="-.", lw=1.5, label="Sidorenko (1982) asymptotic: $2/5 = 0.4000$")
ax1.plot(ns, env_pi, color="#1b6ca8", lw=2.1, label="Certified single-term envelope (this work)")

ax1.scatter([17, 74], [U_cert + K56 / 11.0, U_cert + K56 / 68.0],
            color=["#d95f02", "#1b6ca8"], s=34, zorder=6, edgecolor="black", lw=0.6)
ax1.annotate("Beats KNS\n($n = 17$)", xy=(17, U_cert + K56 / 11.0), xytext=(23, 0.488),
             fontsize=7.6, arrowprops=dict(arrowstyle="->", lw=0.75, color="#333333"))
ax1.annotate("Beats Sidorenko $2/5$\n($n = 74$)", xy=(74, U_cert + K56 / 68.0), xytext=(110, 0.422),
             fontsize=7.6, arrowprops=dict(arrowstyle="->", lw=0.75, color="#333333"))

ax1.set_xscale("log")
ax1.set_xlim(10, 1050)
ax1.set_ylim(0.384, 0.535)
ax1.xaxis.set_major_locator(FixedLocator([10, 17, 30, 74, 200, 500, 1000]))
ax1.xaxis.set_major_formatter(FixedFormatter(["10", "17", "30", "74", "200", "500", "1000"]))
ax1.set_xlabel("Number of vertices $n$ (log scale)")
ax1.set_ylabel(r"Upper bound on $\mathrm{ex}(n, H_4^5) / \binom{n}{5}$")
ax1.set_title(r"(a) Certified Single-Term Finite-$n$ Envelope for $H_4^5$")
ax1.grid(True, which="major", linestyle=":", linewidth=0.5, alpha=0.55)
ax1.legend(loc="upper right", frameon=True, framealpha=0.92)

# Panel (b)
labels = [
    "Averaging $3/6$\n(trivial)",
    "$\\mathrm{ex}(7, H_4^5) = 10$\n($10/21$)",
    "$\\mathrm{ex}(8, H_4^5) = 26$\n+ KNS ($0.45714$)",
    "Link reduction\n$\\pi(H_4^4) \\leq 0.46854$",
    "Sidorenko (1982)\n$2/5 = 0.4000$",
    "This work ($N=7$)\n$0.389769$",
]
# Order cleanly from weakest to sharpest!
labels = [
    "Averaging $3/6$\n(elementary)",
    "$\\mathrm{ex}(7, H_4^5) = 10$\n($10/21$)",
    "Link from $H_4^4$\n(Eriksson 2026)",
    "$T_3(8,6,5) = 30$\n+ KNS limit",
    "Sidorenko (1982)\n$2/5 = 0.4000$",
    "This work ($N=7$)\nExact zero-float cert.",
]
vals = [
    0.500000,
    10.0 / 21.0,
    0.46854384,
    1.0 - T3_kns[1000] / math.comb(1000, 5),
    0.400000,
    U_cert,
]
colors = ["#bdbdbd", "#969696", "#e6ab02", "#d95f02", "#7570b3", "#1b6ca8"]
y_pos = np.arange(len(labels))
bars = ax2.barh(y_pos, vals, height=0.58, color=colors, edgecolor="#333333", linewidth=0.6)
ax2.axvline(0.40, color="#7570b3", ls="-.", lw=1.0, alpha=0.7)
for bar, v in zip(bars, vals):
    ax2.text(v + 0.0025, bar.get_y() + bar.get_height() / 2.0, f"{v:.6f}",
             va="center", ha="left", fontsize=8.0, fontweight="bold" if v < 0.395 else "normal")

ax2.set_yticks(y_pos)
ax2.set_yticklabels(labels, fontsize=8.0)
ax2.invert_yaxis()
ax2.set_xlim(0.35, 0.545)
ax2.set_xlabel(r"Certified/published upper bound on $\pi(H_4^5)$")
ax2.set_title(r"(b) Upper Bounds on $\pi(H_4^5)$ (1982–2026)")
ax2.grid(True, axis="x", linestyle=":", linewidth=0.5, alpha=0.55)

repo_root = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
fig_dir = os.path.join(repo_root, "figures")
os.makedirs(fig_dir, exist_ok=True)
out_pdf = os.path.join(fig_dir, "turan_h4_5_bounds.pdf")
out_png = os.path.join(fig_dir, "turan_h4_5_bounds.png")
fig.savefig(out_pdf, format="pdf")
fig.savefig(out_png, format="png", dpi=200)
print(f"Wrote {out_pdf} ({os.path.getsize(out_pdf):,d} B) and {out_png}")
