-- Prove2me | Theorems.hex_52.hex_b8.Thm_GlobalTheory_MomOne_TwistMom_continuous_zc
-- name    : GlobalTheory.MomOne.TwistMom.continuous_zc
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T13:01:01.72394+00:00
-- url     : https://prove2.me/theorems/52b83d24-ba4c-5afa-ac0e-d04d9de2a0f9
-- title:
--   Twist Mom: continuous zc
-- statement:
--   The Twist Mom construction uses the continuous zc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/TwistedMeasureMomentsEqShiftedSeriesJets.lean#L19-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/TwistedMeasureMomentsEqShiftedSeriesJets.lean#L19-L22

import Mathlib
import Definitions.hex_99.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmLatticeCommutatorPairingPowEqOneOfGoodLift
import Definitions.hex_24.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ConstantCoeffShiftS
import Definitions.hex_f9.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_TwistedMeasureMomentsEqShiftedSeriesJets
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PowerSeries GlobalTheory.MomOne
open scoped ComplexConjugate BigOperators Topology
open GlobalTheory GlobalTheory.MomOne GlobalTheory.MomOne.TwistMom
open GlobalTheory.MomOne.Shift
variable {q : ℕ} [Fact q.Prime]

theorem GlobalTheory.MomOne.TwistMom.continuous_zc : Continuous (zc : ℤ_[q] → ℂ_[q]) := by sorry
