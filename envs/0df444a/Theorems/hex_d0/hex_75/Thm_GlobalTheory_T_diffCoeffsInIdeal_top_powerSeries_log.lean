-- Prove2me | Theorems.hex_d0.hex_75.Thm_GlobalTheory_T_diffCoeffsInIdeal_top_powerSeries_log
-- name    : GlobalTheory.T.diffCoeffsInIdeal_top_powerSeries_log
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T11:25:49.417957+00:00
-- url     : https://prove2.me/theorems/d0753ef1-2ed2-50ea-acf1-2d007a5c93f4
-- title:
--   T: diff Coeffs In Ideal top power Series log
-- statement:
--   The T construction uses the diff Coeffs In Ideal top power Series log property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DiffCoeffsInIdealTopPowerSeriesLogStatement.lean#L14-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DiffCoeffsInIdealTopPowerSeriesLogStatement.lean#L14-L15

import Mathlib
import Definitions.hex_71.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiffCoeffsInIdealTopPowerSeriesLog
import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_38.hex_01.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_FormalExpMulFormalExpNeg
import Definitions.hex_6f.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueHasPAdicPowerSeriesValueOfDiffCoeffsStatement
import Definitions.hex_ce.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasPAdicPowerSeriesValueAddSmulMapStatement
import Definitions.hex_66.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasPAdicPowerSeriesValueMapOfContinuousEvaluatioStatement
import Definitions.hex_f9.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PAdicEvaluationSubstCompatibleThickeningStatement
import Definitions.hex_43.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasPAdicPowerSeriesValueSubMemPdIdealStatement
import Definitions.hex_70.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PadicContinuousEvaluationExistsUniqueSubstNaturaStatement
import Definitions.hex_aa.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiffCoeffsInIdealTopPowerSeriesLogStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat GlobalTheory.FormalCalc
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.diffCoeffsInIdeal_top_powerSeries_log : ∀ (B Q : Type) [CommRing B] [CommRing Q] [Algebra B Q] [Algebra ℚ Q], DIn (⊤ : Ideal B) (PowerSeries.log Q : MvPowerSeries Unit Q) := by sorry
