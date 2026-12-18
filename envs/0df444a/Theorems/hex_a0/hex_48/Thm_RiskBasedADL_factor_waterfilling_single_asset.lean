-- Prove2me | Theorems.hex_a0.hex_48.Thm_RiskBasedADL_factor_waterfilling_single_asset
-- name    : RiskBasedADL.factor_waterfilling_single_asset
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:17:46.468655+00:00
-- url     : https://prove2.me/theorems/a0488d29-32e7-5bae-8e5b-16fbdeff8df2
-- title:
--   Theorem 3.9 — factor water-filling for single-asset ADL: implementable and optimal
-- statement:
--   Under Assumptions 3.1, 3.2 and 3.6, suppose only asset $k_0$ is subject to ADL ($Q^k=0$ for all $k\ne k_0$) and $v^{k_0}\ne0$. Let $\eta^\star$ be any solution of the budget equation (30). Then some allocation $x^\star\in X$ has $\ell^{(v)}_i(x^\star_i)=\ell^\star_i(\eta^\star)$ for all $i$, and this $x^\star$ is optimal for (15).
--
--   Differences from the source:
--   - encoding: Assumptions 3.1–3.6 (standing in Section 3.4) → Assumptions 3.1, 3.2, 3.6; 3.3 not stated separately; reason: 3.3 (p_T integrable) follows from 3.6 (p_T = pτ + ϵv, E|ϵ| < ∞); no instance changes
-- source:
--   Campbell, Hey, Moallemi, Nutz, Risk-Based Auto-Deleveraging, arXiv:2603.15963v2, Theorem 3.9, p. 25

import Mathlib
import Definitions.hex_e7.hex_71.Def_RiskBasedADL_MultiAsset
import Definitions.hex_92.hex_89.Def_RiskBasedADL_SingleFactor

open MeasureTheory

namespace RiskBasedADL

/-- **Theorem 3.9** (Factor water-filling for single-asset ADL; arXiv:2603.15963v2, Theorem 3.9, p. 25). Suppose that
only asset `k₀` is subject to ADL (`Qᵏ = 0` for all `k ≠ k₀`) and `v^{k₀} ≠ 0`. Then clipped
water-filling on factor leverage is implementable and optimal for (15): for any solution `η⋆` of
the budget equation (30), with targets `ℓ⋆ᵢ(η⋆)` from (28), there is an allocation `x⋆ ∈ X` with
`ℓ^(v)_i(x⋆ᵢ) = ℓ⋆ᵢ(η⋆)` for all `i`, and `x⋆` is optimal for (15).

**Formalization Note** Assumptions 3.1, 3.2 and 3.6 are the standing assumptions of Section 3.4 / Appendix B.6
("Assumptions 3.1–3.6"); Assumption 3.3 is implied by 3.6 (`p_T = pτ + ϵ v` with `E|ϵ| < ∞`). -/
theorem factor_waterfilling_single_asset {n d : ℕ} (M : MultiAssetModel n d) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (pT : Ω → Fin d → ℝ) (v : Fin d → ℝ) (ϵ : Ω → ℝ)
    (h31 : M.Assumption31) (h32 : M.Assumption32) (h36 : Assumption36 P M.pτ v ϵ pT)
    (k₀ : Fin d) (hQ : ∀ k, k ≠ k₀ → M.Q k = 0) (hv : v k₀ ≠ 0) :
    ∀ η : ℝ, M.BudgetEq P ϵ v η → ∃ xs ∈ M.feasible,
      (∀ i, M.factorLev v i (xs i) = M.ellStar P ϵ v i η) ∧ M.IsOptimal P pT xs := by sorry

end RiskBasedADL
