-- Prove2me | Theorems.hex_69.hex_00.Thm_CoherentZThreshold_eq_143
-- name    : CoherentZThreshold.eq_143
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T07:25:18.40519+00:00
-- url     : https://prove2.me/theorems/6900a9d4-41bb-5fcf-a501-655c03bd385b
-- title:
--   Eq. (143): $\|L_{\alpha'|\mu}-L_{\alpha|\mu}\|_A\le\frac{2x_b}{1-e\Delta x_b}ne^{-bd_Z}$
-- statement:
--   Fix a CSS code and angles $\theta\in(-\pi/4,\pi/4)^n$. Let $k\ge1$, let $\Delta\ge1$ bound the maximum degree of $\mathcal G_X$ and let $b>0$ satisfy (128). Then for all $\alpha,\alpha',\mu\in\mathbb F_2^k$,
--   $$\|L_{\alpha'|\mu}-L_{\alpha|\mu}\|_A\le\frac{2x_b}{1-e\Delta x_b}\,n\,e^{-bd_Z}.$$
--
--   Differences from the source:
--   - encoding: a CSS code of Sec. II B with fixed logical matrices $O_X,O_Z$ → `CSSCode n mX mZ k`, bundling $H_X,H_Z,O_X,O_Z$ with full row rank, $H_ZH_X^\top=0$, (5) and (7)–(9); reason: the standing assumptions of Sec. II B as structure fields; the same codes
--   - encoding: "$\Delta\ge1$ an upper bound on the maximum degree of $\mathcal G_X$" → a real $\Delta\ge1$ with $\deg(j)\le\Delta$ for every $j$; reason: the same condition; a natural-number bound is a special case
--   - reading: $d_Z=\min\{\mathrm{wt}(\mathbf e):\mathbf eH_X^\top=0,\ \mathbf eO_X^\top\neq0\}$ (16), a minimum over a set nonempty only when $k\ge1$ → `CSSCode.dZ` (`sInf` in ℕ) with the hypothesis $1\le k$; reason: $d_Z$ is defined only for $k\ge1$; every code to which the paper applies the statement has $k\ge1$
-- source:
--   Tamiya, Koashi, Proof of a positive coherent-error threshold for topological quantum codes, arXiv:2609.20708v1, Eq. (143), p. 16

import Mathlib
import Definitions.hex_49.hex_85.Def_CoherentZThreshold_Polymer

open Matrix Filter Topology

namespace CoherentZThreshold

/-- **Eq. (143)** (p. 16). Under (128), for a code with `k ≥ 1` and all `α, α', µ`,
`‖L_{α'|µ} − L_{α|µ}‖_A ≤ (2x_b/(1 − e∆x_b)) n e^{−b d_Z}`. -/
theorem eq_143 {n mX mZ k : ℕ} (C : CSSCode n mX mZ k) (hk : 1 ≤ k) (θ : Fin n → ℝ) (hθ : ∀ j, |θ j| < Real.pi / 4) (Δ : ℝ) (hΔ : 1 ≤ Δ) (hdeg : ∀ j, (degree C.HX j : ℝ) ≤ Δ) (b : ℝ) (hb : 0 < b)
    (h128 : xb θ b < 1 / ((Real.exp 1 + 1) * Δ + 1)) :
    ∀ α α' μ : F2Vec k,
      fourierOneNorm (fun x => clusterL C θ α' μ x - clusterL C θ α μ x) ≤
        2 * xb θ b / (1 - Real.exp 1 * Δ * xb θ b) * (n : ℝ) * Real.exp (-b * (C.dZ : ℝ)) := by sorry

end CoherentZThreshold
