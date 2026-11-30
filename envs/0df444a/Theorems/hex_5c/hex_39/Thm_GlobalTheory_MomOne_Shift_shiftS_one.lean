-- Prove2me | Theorems.hex_5c.hex_39.Thm_GlobalTheory_MomOne_Shift_shiftS_one
-- name    : GlobalTheory.MomOne.Shift.shiftS_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T12:39:35.327929+00:00
-- url     : https://prove2.me/theorems/5c39bfda-65fe-42a2-826e-16b0fbaf2e23
-- title:
--   Shift: shift S one
-- statement:
--   The Shift construction uses the shift S one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ConstantCoeffShiftS.lean#L130-L137
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ConstantCoeffShiftS.lean#L130-L137

import Mathlib
import Definitions.hex_99.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmLatticeCommutatorPairingPowEqOneOfGoodLift
import Definitions.hex_24.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ConstantCoeffShiftS
import Theorems.hex_03.hex_4b.Thm_GlobalTheory_MomOne_Basic_shiftS_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.MomOne
open scoped ComplexConjugate BigOperators Topology
noncomputable section
open GlobalTheory GlobalTheory.MomOne GlobalTheory.MomOne.Shift
variable {q : ℕ} [Fact q.Prime]

theorem GlobalTheory.MomOne.Shift.shiftS_one (f : ℂ_[q]⟦X⟧) : shiftS 1 f = f := by sorry
