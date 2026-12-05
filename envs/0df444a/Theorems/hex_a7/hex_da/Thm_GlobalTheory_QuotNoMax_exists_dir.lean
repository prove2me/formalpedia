-- Prove2me | Theorems.hex_a7.hex_da.Thm_GlobalTheory_QuotNoMax_exists_dir
-- name    : GlobalTheory.QuotNoMax.exists_dir
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T10:44:16.71658+00:00
-- url     : https://prove2.me/theorems/a7dadfc4-1a15-5ece-bf8e-3226317b68a9
-- title:
--   Quot No Max: exists dir
-- statement:
--   The Quot No Max construction uses the exists dir property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/QuotientNoPositiveMaxOffCommonZeros.lean#L15-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/QuotientNoPositiveMaxOffCommonZeros.lean#L15-L48

import Mathlib
import Definitions.hex_8d.hex_da.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_Generic
import Definitions.hex_bd.hex_c0.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_LocalUnfoldBStatementHolds
import Definitions.hex_0c.hex_b2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_CuspidalExponentialDecay
import Definitions.hex_e2.hex_bf.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_BigStatementPf
import Definitions.hex_bd.hex_33.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_OntoWeightStatementPfA
import Definitions.hex_fe.hex_b9.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_DerivDerivNonposOfIsLocalMax
import Definitions.hex_0e.hex_91.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_LeviLogSumSqFibreZeroAndNonposAtMaxStatement
import Definitions.hex_21.hex_89.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_QuotientNoPositiveMaxOffCommonZeros
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates MeasureTheory Topology GlobalTheory.Shares
open scoped ContDiff ENNReal Matrix
open GlobalTheory GlobalTheory.QuotNoMax

theorem GlobalTheory.QuotNoMax.exists_dir {n : ℕ} (s : Fin n → V n → ℂ) (k0 : Fin n) (z0 : V n) (hc : ContinuousAt (s k0) z0)
    (h0 : s k0 z0 ≠ 0) :
    ∃ ξ : Fin n → ℂ, ξ ≠ 0 ∧ ∀ k, fderiv ℂ (fun z => s k z / s k0 z) z0 (WithLp.toLp 2 ξ) = 0 := by sorry
