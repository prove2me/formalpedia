-- Prove2me | Theorems.hex_aa.hex_51.Thm_GlobalTheory_T_powerSeriesLinearCoefficients_mvPowerSeriesFormalLog
-- name    : GlobalTheory.T.powerSeriesLinearCoefficients_mvPowerSeriesFormalLog
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T09:41:59.032719+00:00
-- url     : https://prove2.me/theorems/aa511497-a51e-5dd6-a33f-65591a3fd7fb
-- title:
--   T: power Series Linear Coefficients mv Power Series Formal Log
-- statement:
--   The T construction uses the power Series Linear Coefficients mv Power Series Formal Log property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PowerSeriesLinearCoefficientsMvPowerSeriesFormalStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PowerSeriesLinearCoefficientsMvPowerSeriesFormalStatement.lean#L7-L8

import Mathlib
import Definitions.hex_25.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowerSeriesLinearCoefficientsMvPowerSeriesFormal
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_38.hex_01.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_FormalExpMulFormalExpNeg
import Definitions.hex_5f.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowerSeriesLinearCoefficientsMvPowerSeriesFormalStatement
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

theorem GlobalTheory.T.powerSeriesLinearCoefficients_mvPowerSeriesFormalLog : ∀ (Q : Type) [CommRing Q] [Algebra ℚ Q] (d : ℕ) (g : MvPowerSeries (Fin d) Q), constantCoeff g = 1 → ∀ i, lin (formalLog g) i = lin g i := by sorry
