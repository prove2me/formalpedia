-- Prove2me | Theorems.hex_67.hex_d5.Thm_CoherentZThreshold_proposition_9
-- name    : CoherentZThreshold.proposition_9
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T07:24:52.217095+00:00
-- url     : https://prove2.me/theorems/67d51a1f-ec3e-557f-aec6-66bb4ec72ffb
-- title:
--   Proposition 9: $\|g_{\alpha,\alpha+\mu}-g_{\mathrm{ave}|\mu}\|_A\le(1-2^{-k})C_1ne^{-bd_Z}$
-- statement:
--   Fix a CSS code and angles $\theta\in(-\pi/4,\pi/4)^n$. Let $k\ge1$, let $\Delta\ge1$ bound the maximum degree of $\mathcal G_X$ and let $b>0$ satisfy (128). Then for all $\alpha,\mu\in\mathbb F_2^k$,
--   $$\|g_{\alpha,\alpha+\mu}-g_{\mathrm{ave}|\mu}\|_A\le(1-2^{-k})\,C_1\,n\,e^{-bd_Z},\qquad C_1=\max\{e^{C_0}-1,2\},\ C_0=\frac{2x_b}{1-e\Delta x_b}.$$
--
--   Differences from the source:
--   - encoding: a CSS code of Sec. II B with fixed logical matrices $O_X,O_Z$ → `CSSCode n mX mZ k`, bundling $H_X,H_Z,O_X,O_Z$ with full row rank, $H_ZH_X^\top=0$, (5) and (7)–(9); reason: the standing assumptions of Sec. II B as structure fields; the same codes
--   - encoding: "$\Delta\ge1$ an upper bound on the maximum degree of $\mathcal G_X$" → a real $\Delta\ge1$ with $\deg(j)\le\Delta$ for every $j$; reason: the same condition; a natural-number bound is a special case
--   - reading: $d_Z=\min\{\mathrm{wt}(\mathbf e):\mathbf eH_X^\top=0,\ \mathbf eO_X^\top\neq0\}$ (16), a minimum over a set nonempty only when $k\ge1$ → `CSSCode.dZ` (`sInf` in ℕ) with the hypothesis $1\le k$; reason: $d_Z$ is defined only for $k\ge1$; every code to which the paper applies the statement has $k\ge1$
-- source:
--   Tamiya, Koashi, Proof of a positive coherent-error threshold for topological quantum codes, arXiv:2609.20708v1, Proposition 9, p. 16

import Mathlib
import Definitions.hex_49.hex_85.Def_CoherentZThreshold_Polymer

open Matrix Filter Topology

namespace CoherentZThreshold

/-- **Proposition 9** (Eq. (135), p. 16). Let `∆ ≥ 1` bound the maximum degree of `G_X` and `b > 0`
satisfy (128). Then for a code with `k ≥ 1` and all `α, µ`,
`‖g_{α,α+µ} − g_ave|µ‖_A ≤ (1 − 2^{−k}) C₁ n e^{−b d_Z}`, `C₁ = max{e^{C₀} − 1, 2}`,
`C₀ = 2x_b/(1 − e∆x_b)`. -/
theorem proposition_9 {n mX mZ k : ℕ} (C : CSSCode n mX mZ k) (hk : 1 ≤ k) (θ : Fin n → ℝ) (hθ : ∀ j, |θ j| < Real.pi / 4) (Δ : ℝ) (hΔ : 1 ≤ Δ) (hdeg : ∀ j, (degree C.HX j : ℝ) ≤ Δ) (b : ℝ) (hb : 0 < b)
    (h128 : xb θ b < 1 / ((Real.exp 1 + 1) * Δ + 1)) :
    ∀ α μ : F2Vec k,
      fourierOneNorm (gConv C θ α (α + μ) - gAve C θ μ) ≤
        (1 - ((2 : ℝ) ^ k)⁻¹) *
          max (Real.exp (2 * xb θ b / (1 - Real.exp 1 * Δ * xb θ b)) - 1) 2 *
            (n : ℝ) * Real.exp (-b * (C.dZ : ℝ)) := by sorry

end CoherentZThreshold
