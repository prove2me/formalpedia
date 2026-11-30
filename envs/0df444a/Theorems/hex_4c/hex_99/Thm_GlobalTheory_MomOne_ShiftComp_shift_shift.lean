-- Prove2me | Theorems.hex_4c.hex_99.Thm_GlobalTheory_MomOne_ShiftComp_shift_shift
-- name    : GlobalTheory.MomOne.ShiftComp.shift_shift
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T00:54:05.158277+00:00
-- url     : https://prove2.me/theorems/4c99f2fb-b706-5cce-ba08-972dc2685642
-- title:
--   Shift Comp: shift shift
-- statement:
--   The Shift Comp construction uses the shift shift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/CpSeriesMultiplicativeShiftCompAndSubst.lean#L139-L147
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/CpSeriesMultiplicativeShiftCompAndSubst.lean#L139-L147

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

theorem GlobalTheory.MomOne.ShiftComp.shift_shift (ζ ξ : ℂ_[q]) (f : ℂ_[q]⟦X⟧) (hζ : ‖ζ - 1‖ < 1) (hξ : ‖ξ - 1‖ < 1) (hf : Bdd f) :
    shiftS ζ (shiftS ξ f) = shiftS (ζ * ξ) f := by sorry
