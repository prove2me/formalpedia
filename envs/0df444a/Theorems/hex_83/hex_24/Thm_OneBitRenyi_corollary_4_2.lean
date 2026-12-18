-- Prove2me | Theorems.hex_83.hex_24.Thm_OneBitRenyi_corollary_4_2
-- name    : OneBitRenyi.corollary_4_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:20:16.713944+00:00
-- url     : https://prove2.me/theorems/8324146e-4e0e-5e60-8b11-f1df7c07db3c
-- title:
--   Corollary 4.2 — one-copy bounds at all orders from $\Gamma_K(W)\le C$
-- statement:
--   Let $W=(W_1,\dots,W_K)$ be unitaries in $U(m)$ with $\Gamma_K(W)\le C$, and put $a=1+C^2/K$, $b=1+C$ (22). Every output $\sigma=\Phi(X)$ of a state satisfies $\mathrm{Tr}\,\sigma^2\le a/K$ and $\|\sigma\|\le b/K$ (23). Consequently
--
--   $$
--   H_{\min,p}(\Phi)\ge\log K-\log a\ \ (0\le p\le2),\qquad H_{\min,p}(\Phi)\ge\log K-\frac{\log a+(p-2)\log b}{p-1}\ \ (2\le p<\infty),\qquad H_{\min,\infty}(\Phi)\ge\log K-\log b .
--   $$
--
--   Differences from the source:
--   - encoding: input dimension $m$ → `0 < m`; reason: the Bell vector (6) and $\mathcal D(\mathbb C^m)$ need $m\ge1$; excludes only the undefined case $m=0$
--   - encoding: a finite tuple with $1/K$ → `0 < K`; reason: excludes only the empty tuple
--   - encoding: $2\le p<\infty$ → a real `p ≥ 2` passed as `ENNReal.ofReal p`; reason: Lean convention; same instances
-- source:
--   G. Zhen, C. Zhu, R. Chen, X. Wang, Almost One Bit Violation of Minimum-Output Rényi Entropy Additivity Simultaneously at All Orders, arXiv:2609.18747v1, Corollary 4.2, p. 11

import Mathlib
import Definitions.hex_ef.hex_7b.Def_OneBitRenyi_Renyi
import Definitions.hex_fd.hex_e1.Def_OneBitRenyi_Channel
import Definitions.hex_b9.hex_dd.Def_OneBitRenyi_Radius
import Definitions.hex_26.hex_d3.Def_OneBitRenyi_Model

open Matrix
open scoped ENNReal ComplexOrder

namespace OneBitRenyi

/-- **Corollary 4.2** (one-copy bounds at all orders), arXiv:2609.18747v1, p. 11. For a unitary
tuple `W = (W_1, …, W_K)` in `U(m)` with `Γ_K(W) ≤ C`, put `a = 1 + C²/K`, `b = 1 + C` (22). Every
output `σ = Φ(X)` of a state satisfies `Tr σ² ≤ a/K` and `‖σ‖ ≤ b/K` (23); consequently
`H_{min,p}(Φ) ≥ log K − log a` for `0 ≤ p ≤ 2` (24),
`H_{min,p}(Φ) ≥ log K − (log a + (p − 2) log b)/(p − 1)` for `2 ≤ p < ∞` (25), and
`H_{min,∞}(Φ) ≥ log K − log b` (26). -/
theorem corollary_4_2 {m K : ℕ} (hm : 0 < m) (hK : 0 < K) (W : Fin K → Matrix (Fin m) (Fin m) ℂ)
    (hW : ∀ i, W i ∈ Matrix.unitaryGroup (Fin m) ℂ) (C : ℝ) (hC : GammaK W ≤ C) :
    (∀ X : Matrix (Fin m) (Fin m) ℂ, IsDensity X →
      (phiW W X * phiW W X).trace.re ≤ aC K C / K ∧ opNorm (phiW W X) ≤ bC C / K) ∧
    (∀ p : ℝ≥0∞, p ≤ 2 → Real.log K - Real.log (aC K C) ≤ Hmin p (phiW W)) ∧
    (∀ p : ℝ, 2 ≤ p → Real.log K - (Real.log (aC K C) + (p - 2) * Real.log (bC C)) / (p - 1) ≤
      Hmin (ENNReal.ofReal p) (phiW W)) ∧
    Real.log K - Real.log (bC C) ≤ Hmin ⊤ (phiW W) := by sorry

end OneBitRenyi
