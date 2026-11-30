-- Prove2me | Theorems.hex_d5.hex_4f.Thm_GlobalTheory_MomOne_ShiftComp_continuous_coeff_shift_mulS
-- name    : GlobalTheory.MomOne.ShiftComp.continuous_coeff_shift_mulS
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T00:53:34.243945+00:00
-- url     : https://prove2.me/theorems/d54f8e97-d179-58f3-893c-ea0f893f63d7
-- title:
--   Shift Comp: continuous coeff shift mul S
-- statement:
--   The Shift Comp construction uses the continuous coeff shift mul S property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/CpSeriesMultiplicativeShiftCompAndSubst.lean#L210-L222
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/CpSeriesMultiplicativeShiftCompAndSubst.lean#L210-L222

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

theorem GlobalTheory.MomOne.ShiftComp.continuous_coeff_shift_mulS {ζ : ℂ_[q]} (hζ : ‖ζ - 1‖ < 1) (n : ℕ) :
    Continuous fun a : ℤ_[q] => coeff n (shiftS ζ (mulS a)) := by sorry
