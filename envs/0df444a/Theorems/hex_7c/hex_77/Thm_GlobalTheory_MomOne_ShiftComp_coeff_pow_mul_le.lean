-- Prove2me | Theorems.hex_7c.hex_77.Thm_GlobalTheory_MomOne_ShiftComp_coeff_pow_mul_le
-- name    : GlobalTheory.MomOne.ShiftComp.coeff_pow_mul_le
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T00:53:37.571755+00:00
-- url     : https://prove2.me/theorems/7c7779a8-cd07-55f0-90a4-7b8da279237a
-- title:
--   Shift Comp: coeff pow mul le
-- statement:
--   The Shift Comp construction uses the coeff pow mul le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/CpSeriesMultiplicativeShiftCompAndSubst.lean#L15-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/CpSeriesMultiplicativeShiftCompAndSubst.lean#L15-L36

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

theorem GlobalTheory.MomOne.ShiftComp.coeff_pow_mul_le (u h : ℂ_[q]⟦X⟧) (B : ℝ) (hu : Bd 1 u) (hh : Bd B h) (N : ℕ) :
    ∀ n, ‖coeff n (u ^ N * h)‖ ≤ B * ‖coeff 0 u‖ ^ (N - n) := by sorry
