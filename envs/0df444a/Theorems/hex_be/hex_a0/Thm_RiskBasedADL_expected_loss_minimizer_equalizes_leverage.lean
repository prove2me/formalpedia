-- Prove2me | Theorems.hex_be.hex_a0.Thm_RiskBasedADL_expected_loss_minimizer_equalizes_leverage
-- name    : RiskBasedADL.expected_loss_minimizer_equalizes_leverage
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:18:16.222864+00:00
-- url     : https://prove2.me/theorems/bea06447-416e-5693-9201-514a01e8fc9a
-- title:
--   Proposition A.3 — expected-loss minimizers equalize post-ADL leverage
-- statement:
--   Under Assumptions 2.1–2.3, let $x^\star$ solve (6). Then:
--   - $x^\star_i<q_i$ for every $i$;
--   - there is $\bar\ell\in[0,\max_i\ell_i(0)]$ such that $x^\star_i>0\Rightarrow\ell_i(x^\star_i)=\bar\ell$ and $x^\star_i=0\Rightarrow\ell_i(0)\le\bar\ell$.
--
--   Differences from the source:
--   - encoding: maxᵢ over the accounts → ⨆ over Fin n; reason: Assumption 2.1 with Q > 0 forces n ≥ 1, so ⨆ is the maximum
-- source:
--   Campbell, Hey, Moallemi, Nutz, Risk-Based Auto-Deleveraging, arXiv:2603.15963v2, Proposition A.3, p. 40

import Mathlib
import Definitions.hex_c0.hex_f7.Def_RiskBasedADL_SingleAsset
import Definitions.hex_f7.hex_56.Def_RiskBasedADL_PriceModel

open MeasureTheory

namespace RiskBasedADL

/-- **Proposition A.3** (Equalization of post-ADL leverage; arXiv:2603.15963v2, Proposition A.3, p. 40). Under
Assumptions 2.1–2.3, if `x⋆` solves (6) then `x⋆ᵢ < qᵢ` for all `i` and there is a cutoff level
`ℓ̄ ∈ [0, maxᵢ ℓᵢ(0)]` such that `x⋆ᵢ > 0 ⟹ ℓᵢ(x⋆ᵢ) = ℓ̄` and `x⋆ᵢ = 0 ⟹ ℓᵢ(0) ≤ ℓ̄`. -/
theorem expected_loss_minimizer_equalizes_leverage {n : ℕ} (M : SingleAssetModel n) (h21 : M.Assumption21) (h22 : M.Assumption22)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (pT : Ω → ℝ)
    (h23 : Assumption23 P M.pτ pT) (xs : Fin n → ℝ) (hxs : M.SolvesExpectedLoss P pT xs) :
    (∀ i, xs i < M.q i) ∧
      ∃ lbar ∈ Set.Icc 0 M.maxLev0, ∀ i,
        (0 < xs i → M.lev i (xs i) = lbar) ∧ (xs i = 0 → M.lev i 0 ≤ lbar) := by sorry

end RiskBasedADL
