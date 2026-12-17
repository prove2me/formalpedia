-- Prove2me | Theorems.hex_a7.hex_dc.Thm_CoherentZThreshold_eq_66_67
-- name    : CoherentZThreshold.eq_66_67
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T07:25:18.517625+00:00
-- url     : https://prove2.me/theorems/a7dc4829-b3d1-5dd3-adf3-cb6520698b40
-- title:
--   Eqs. (66)–(67): $\delta_{\mathrm{th}}=1/(e(6e+7))\approx1.6\times10^{-2}$ for $(4,2)$-QLDPC codes and the angle form of the condition
-- statement:
--   For $(r,c)=(4,2)$: $\Delta_0=c(r-1)=6$ and $\delta_{\mathrm{th}}=1/(e(6e+7))$, with $0.0155\le\delta_{\mathrm{th}}<0.0165$ (66). For every $n$ and angles $\theta\in(-\pi/4,\pi/4)^n$: $\max_j|\tan2\theta_j|<\delta_{\mathrm{th}}$ iff $\max_j|\theta_j|<\frac12\arctan\delta_{\mathrm{th}}$, and $0.00245\pi\le\frac12\arctan\delta_{\mathrm{th}}<0.00255\pi$ (67).
--
--   Differences from the source:
--   - reading: "$\approx1.6\times10^{-2}$" and "$\approx2.5\times10^{-3}\pi$" → the rounding intervals $[0.0155,0.0165)$ and $[0.00245\pi,0.00255\pi)$; reason: two significant digits as printed ($\delta_{\mathrm{th}}=0.015782\ldots$, $\frac12\arctan\delta_{\mathrm{th}}=0.0025116\ldots\pi$)
--   - reading: the surface-code parameters $[[d^2,1,d]]$, weights $\le4$, $\le2$, quoted from [18–20] → not stated; reason: quoted facts about another construction; (66)–(67) depend only on $(r,c)=(4,2)$
--   - generalization: "for a fixed code" (so $n\ge1$) → every $n$, including $n=0$; reason: at $n=0$ both maxima are $0$ and both sides hold; the case $n\ge1$ is the paper's
-- source:
--   Tamiya, Koashi, Proof of a positive coherent-error threshold for topological quantum codes, arXiv:2609.20708v1, Eqs. (66)–(67), p. 7

import Mathlib
import Definitions.hex_49.hex_85.Def_CoherentZThreshold_Polymer

open Matrix Filter Topology

namespace CoherentZThreshold

/-- **Eqs. (66)–(67)** (p. 7). For `(r, c) = (4, 2)`: `∆₀ = c(r − 1) = 6` and
`δ_th = 1/(e(6e + 7)) ≈ 1.6 × 10⁻²` (66); for angles in `(−π/4, π/4)` the condition
`max_j |tan 2θ_j| < δ_th` is equivalent to `max_j |θ_j| < ½ arctan δ_th ≈ 2.5 × 10⁻³ π` (67).
`≈` is read as the two-significant-digit rounding intervals. -/
theorem eq_66_67 :
    (2 * (4 - 1) = 6 ∧ deltaTh 4 2 = 1 / (Real.exp 1 * (6 * Real.exp 1 + 7))) ∧
    (0.0155 ≤ deltaTh 4 2 ∧ deltaTh 4 2 < 0.0165) ∧
    (∀ (n : ℕ) (θ : Fin n → ℝ), (∀ j, |θ j| < Real.pi / 4) →
      (deltaMax θ < deltaTh 4 2 ↔ ⨆ j : Fin n, |θ j| < 1 / 2 * Real.arctan (deltaTh 4 2))) ∧
    (0.00245 * Real.pi ≤ 1 / 2 * Real.arctan (deltaTh 4 2) ∧
      1 / 2 * Real.arctan (deltaTh 4 2) < 0.00255 * Real.pi) := by sorry

end CoherentZThreshold
