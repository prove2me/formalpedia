-- Prove2me | Theorems.hex_62.hex_7d.Thm_P2M_GlobalTheory_ColApprox_subst_zero__06832194aaef
-- name    : P2M_GlobalTheory_ColApprox_subst_zero__06832194aaef
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T21:45:42.558517+00:00
-- url     : https://prove2.me/theorems/627d45f6-4f4e-579a-9ea2-8ed682195188
-- title:
--   P2 M Global Theory Col Approx subst zero  06832194aaef: P2 M Global Theory Col Approx subst zero  06832194aaef
-- statement:
--   The P2 M Global Theory Col Approx subst zero  06832194aaef construction uses the P2 M Global Theory Col Approx subst zero  06832194aaef property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SubstTwoPointsPowerSeriesZeroOfVanishFirstAxis.lean#L59-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SubstTwoPointsPowerSeriesZeroOfVanishFirstAxis.lean#L59-L60

import Mathlib
import Definitions.hex_90.hex_87.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NonemptyValExtOfOverLa
import Definitions.hex_a1.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetFactorDepthInChartChartIndependent
import Definitions.hex_61.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_RelatedMap
import Definitions.hex_c4.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DerivAt0SubstLinearLipschitz
import Definitions.hex_a3.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubstTwoPointsPowerSeriesZeroOfVanishFirstAxis
import Theorems.hex_8b.hex_81.Thm_P2M_GlobalTheory_FormalCalc_subst_zero__b9c8f67e64a1

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ColApprox
open MvPowerSeries ReciprocityTheory.PGsh ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ ReciprocityTheory.ChartRestriction.G.TB GlobalTheory.FGDepth GlobalTheory.FactorDepth GlobalTheory.LawLog
variable {C : Type} [Field C] {d : ℕ} {τ τ' : Type}

theorem P2M_GlobalTheory_ColApprox_subst_zero__06832194aaef {φ : τ → MvPowerSeries τ' C} (hφ : HasSubst φ) : subst φ (0 : MvPowerSeries τ C) = 0 := by sorry

alias «GlobalTheory».«ColApprox».«subst_zero'» := P2M_GlobalTheory_ColApprox_subst_zero__06832194aaef
