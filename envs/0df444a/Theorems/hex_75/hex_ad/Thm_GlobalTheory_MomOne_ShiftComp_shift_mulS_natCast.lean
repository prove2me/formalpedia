-- Prove2me | Theorems.hex_75.hex_ad.Thm_GlobalTheory_MomOne_ShiftComp_shift_mulS_natCast
-- name    : GlobalTheory.MomOne.ShiftComp.shift_mulS_natCast
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T00:54:01.163567+00:00
-- url     : https://prove2.me/theorems/75adc4f3-5113-5d6e-a43f-0e24b2cbd208
-- title:
--   Shift Comp: shift mul S nat Cast
-- statement:
--   The Shift Comp construction uses the shift mul S nat Cast property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/CpSeriesMultiplicativeShiftCompAndSubst.lean#L191-L208
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/CpSeriesMultiplicativeShiftCompAndSubst.lean#L191-L208

import Mathlib
import Definitions.hex_99.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmLatticeCommutatorPairingPowEqOneOfGoodLift
import Definitions.hex_3a.hex_04.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CpSeriesCoeffNormBoundedRingLaws
import Definitions.hex_24.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ConstantCoeffShiftS
import Definitions.hex_a0.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CpSeriesMultiplicativeShiftCompAndSubst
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
open GlobalTheory GlobalTheory.MomOne GlobalTheory.MomOne.ShiftComp
variable {q : ℕ} [Fact q.Prime]

theorem GlobalTheory.MomOne.ShiftComp.shift_mulS_natCast {ζ : ℂ_[q]} (hζ : ‖ζ - 1‖ < 1) (m : ℕ) :
    shiftS ζ (mulS (m : ℤ_[q])) = C (ζ ^ m) * (1 + mulS (m : ℤ_[q])) - 1 := by sorry
