-- Prove2me | Theorems.hex_ad.hex_e2.Thm_GlobalTheory_MomOne_TwistMom_zc_natCast
-- name    : GlobalTheory.MomOne.TwistMom.zc_natCast
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T12:53:47.678235+00:00
-- url     : https://prove2.me/theorems/ade2c82c-f0ee-4008-8239-cf7431da821a
-- title:
--   Twist Mom: zc nat Cast
-- statement:
--   The Twist Mom construction uses the zc nat Cast property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/TwistedMeasureMomentsEqShiftedSeriesJets.lean#L17-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/TwistedMeasureMomentsEqShiftedSeriesJets.lean#L17-L17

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

theorem GlobalTheory.MomOne.TwistMom.zc_natCast (m : ℕ) : zc (m : ℤ_[q]) = (m : ℂ_[q]) := by sorry
