-- Prove2me | Theorems.hex_78.hex_8d.Thm_CarbonPricingTraffic_theorem_3_3_alpha0_well_defined
-- name    : CarbonPricingTraffic.theorem_3_3_alpha0_well_defined
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T00:32:36.149865+00:00
-- url     : https://prove2.me/theorems/788d33b3-62eb-5e91-9d30-7b620ed90440
-- title:
--   Theorem 3.3 (proof): the threshold $\alpha_0$ in eq. (2) is well defined
-- statement:
--   Fix a commodity $i$ of a network instance with feasible flows $\mathcal F$ and travel times $\tau$ continuous on $\mathcal F$. Let $w_p=\lambda^\top g_{i,p}$ for $p\in\mathcal P_i$ be the weighted externalities of its paths. Then:
--
--   1. the numerator of eq. (2),
--   $$
--   \max\{\tau_{i,q}(x)-\tau_{i,p}(x)\mid p,q\in\mathcal P_i,\ x\in\mathcal F\},
--   $$
--   is attained and is nonnegative;
--   2. $h^*_i=\min_{p\in\mathcal P_i}w_p$ is attained. If some path has $w_p>h^*_i$, then the denominator of eq. (2),
--   $$
--   \min\{w_p-h^*_i\mid p\in\mathcal P_i,\ w_p>h^*_i\},
--   $$
--   is attained and is strictly positive.
--
--   Hence the threshold
--   $$
--   \alpha_0=\max_{i\in I}\frac{\max\{\tau_{i,q}(x)-\tau_{i,p}(x)\mid p,q\in\mathcal P_i,\ x\in\mathcal F\}}{\min\{\lambda^\top g_{i,p}-h^*_i\mid p\in\mathcal P_i,\ \lambda^\top g_{i,p}>h^*_i\}}
--   $$
--   in the proof of Theorem 3.3 is a well-defined nonnegative real number (the fraction being $0$ for commodities whose paths all have $w_p=h^*_i$).
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, proof of Theorem 3.3, eq. (2), p. 13

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- **`α₀` in eq. (2) is well defined, in the proof of Theorem 3.3** (Griesbach, Harks, Klimm,
Markl and Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, p. 13). Fix a
commodity `i`, continuous travel times `τ` on the feasible flows `F`, and the path weights
`w_p = λᵀ g_{i,p}`. Then
1. the numerator `max {τ_{i,q}(x) - τ_{i,p}(x) | p, q ∈ P_i, x ∈ F}` is attained and is `≥ 0`;
2. `h*_i = min_p w_p` is attained, and if some path has `w_p > h*_i`, then the denominator
   `min {w_p - h*_i | p ∈ P_i, w_p > h*_i}` is attained and is `> 0`. -/
theorem theorem_3_3_alpha0_well_defined (N : Inst) (τ : N.Flow → N.Flow)
    (hτ : ContinuousOn τ N.feasible) (i : N.I) (w : N.P i → ℝ) :
    (∃ x₀ ∈ N.feasible, ∃ p₀ q₀ : N.P i, 0 ≤ τ x₀ ⟨i, q₀⟩ - τ x₀ ⟨i, p₀⟩ ∧
      ∀ x ∈ N.feasible, ∀ p q : N.P i, τ x ⟨i, q⟩ - τ x ⟨i, p⟩ ≤ τ x₀ ⟨i, q₀⟩ - τ x₀ ⟨i, p₀⟩) ∧
    ∃ h : ℝ, (∃ p, w p = h) ∧ (∀ p, h ≤ w p) ∧
      ((∃ p, h < w p) → ∃ m : ℝ, 0 < m ∧ (∃ p, h < w p ∧ w p - h = m) ∧
        ∀ p, h < w p → m ≤ w p - h) := by sorry

end CarbonPricingTraffic
