-- Prove2me | Theorems.hex_cb.hex_b8.Thm_GlobalTheory_CharPeriod_pow_dvd_of_theta_pow_dvd
-- name    : GlobalTheory.CharPeriod.pow_dvd_of_theta_pow_dvd
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T20:33:13.593788+00:00
-- url     : https://prove2.me/theorems/cbb83355-3c5a-5bfb-a617-738dc9b23510
-- title:
--   Char Period: pow dvd of theta pow dvd
-- statement:
--   The Char Period construction uses the pow dvd of theta pow dvd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PeriodFormalLogLiftCharacterSeries.lean#L23-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PeriodFormalLogLiftCharacterSeries.lean#L23-L34

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_38.hex_01.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_FormalExpMulFormalExpNeg
import Definitions.hex_6f.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueHasPAdicPowerSeriesValueOfDiffCoeffsStatement
import Definitions.hex_ce.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasPAdicPowerSeriesValueAddSmulMapStatement
import Definitions.hex_f9.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PAdicEvaluationSubstCompatibleThickeningStatement
import Definitions.hex_43.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasPAdicPowerSeriesValueSubMemPdIdealStatement
import Definitions.hex_70.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PadicContinuousEvaluationExistsUniqueSubstNaturaStatement
import Definitions.hex_65.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiffCoeffsInIdealTopFormalLogConstOneStatement
import Definitions.hex_2f.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasValLogOfHasValFormalLogStatement
import Definitions.hex_16.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaEvalCharStatement
import Definitions.hex_25.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasValLogOfMulSelfEqZeroStatement
import Definitions.hex_aa.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiffCoeffsInIdealTopPowerSeriesLogStatement
import Definitions.hex_d4.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubstOneAddXPowLogEqNsmulStatement
import Definitions.hex_d2.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodFormalLogLiftCharacterSeries
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat GlobalTheory.FormalCalc WittVector
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CharPeriod

theorem GlobalTheory.CharPeriod.pow_dvd_of_theta_pow_dvd : ∀ (p : ℕ) [Fact p.Prime] (B O Q : Type) [CommRing B] [CommRing Q] [CommRing O] [Algebra B Q] (θ : B →+* O), IsFrame p Q θ → ∀ (x : B) (N : ℕ), (p : O) ∣ θ x ^ N → ∃ M : ℕ, (p : B) ∣ x ^ M := by sorry
