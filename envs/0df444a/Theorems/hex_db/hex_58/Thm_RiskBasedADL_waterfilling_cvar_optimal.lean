-- Prove2me | Theorems.hex_db.hex_58.Thm_RiskBasedADL_waterfilling_cvar_optimal
-- name    : RiskBasedADL.waterfilling_cvar_optimal
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:18:33.754922+00:00
-- url     : https://prove2.me/theorems/db5873ee-9627-5523-97fb-699207b5bd44
-- title:
--   Lemma A.17 — water-filling is optimal for the CVaR problem (9)
-- statement:
--   Under Assumptions 2.1–2.3, let $t^\star$ be the root of (8). The water-filling allocation $y(t^\star)$ solves the CVaR-ADL problem (9) for every $\beta\in(0,1)$.
--
--   Differences from the source:
--   - encoding: "the water-filling solution" → y(t⋆) for any t⋆ with G(t⋆) = Q; reason: by Theorem 2.4 the root is unique, so this is the water-filling allocation
-- source:
--   Campbell, Hey, Moallemi, Nutz, Risk-Based Auto-Deleveraging, arXiv:2603.15963v2, Lemma A.17, p. 57

import Mathlib
import Definitions.hex_c0.hex_f7.Def_RiskBasedADL_SingleAsset
import Definitions.hex_f7.hex_56.Def_RiskBasedADL_PriceModel
import Definitions.hex_16.hex_40.Def_RiskBasedADL_CVaR

open MeasureTheory

namespace RiskBasedADL

/-- **Lemma A.17** (arXiv:2603.15963v2, Lemma A.17, p. 57). The water-filling solution `x^WF = y(t⋆)` (`t⋆` the root
of (8)) is optimal for (9), for every `β ∈ (0, 1)`, under the standing Assumptions 2.1–2.3. -/
theorem waterfilling_cvar_optimal {n : ℕ} (M : SingleAssetModel n) (h21 : M.Assumption21) (h22 : M.Assumption22)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (pT : Ω → ℝ)
    (h23 : Assumption23 P M.pτ pT) (β : ℝ) (hβ : β ∈ Set.Ioo 0 1) (tstar : ℝ) (hG : M.G tstar = M.Q) :
    M.SolvesCVaR P pT β (M.yCap tstar) := by sorry

end RiskBasedADL
