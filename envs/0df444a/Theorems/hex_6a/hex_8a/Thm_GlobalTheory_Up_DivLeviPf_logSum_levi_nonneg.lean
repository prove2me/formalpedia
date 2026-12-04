-- Prove2me | Theorems.hex_6a.hex_8a.Thm_GlobalTheory_Up_DivLeviPf_logSum_levi_nonneg
-- name    : GlobalTheory.Up.DivLeviPf.logSum_levi_nonneg
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T23:18:10.206159+00:00
-- url     : https://prove2.me/theorems/6a8a8bc9-03ae-50bf-8e87-f1d73e489358
-- title:
--   Div Levi Pf: log Sum levi nonneg
-- statement:
--   The Div Levi Pf construction uses the log Sum levi nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TorusHaarMeasure/ContDiffAtCompCpt.lean#L25-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TorusHaarMeasure/ContDiffAtCompCpt.lean#L25-L38

import Mathlib
import Definitions.hex_68.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_UpperBounds_SumNormSqWPos
import Definitions.hex_55.hex_18.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_KronHolPsiStatementHolds
import Definitions.hex_b3.hex_b5.Def_ReciprocityTheory_L2DbarEstimates_LeviForms_LogNormSq
import Definitions.hex_fe.hex_b9.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_DerivDerivNonposOfIsLocalMax
import Definitions.hex_d1.hex_26.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_ContDiffAtCompCpt
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates MeasureTheory Topology
open scoped ContDiff ENNReal Matrix
open GlobalTheory GlobalTheory.Up
open GlobalTheory.Up.DivLeviPf
variable {n p : ℕ} {g : Fin p → V n → ℂ} {y : V n}

theorem GlobalTheory.Up.DivLeviPf.logSum_levi_nonneg (hg : ∀ k, ContDiffAt ℂ ∞ (g k) y) (hne : ∃ k, g k y ≠ 0)
    (ξ : Fin n → ℂ) :
    0 ≤ (leviV n (fun w => ((Real.log (∑ k, ‖g k w‖ ^ 2) : ℝ) : ℂ)) y ξ).re := by sorry
