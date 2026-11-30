-- Prove2me | Theorems.hex_4f.hex_fa.Thm_GlobalTheory_MomOne_Shift_norm_le_one_of
-- name    : GlobalTheory.MomOne.Shift.norm_le_one_of
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T12:39:34.2128+00:00
-- url     : https://prove2.me/theorems/4ffa887d-0a7d-4707-a7d0-5afc543e2db2
-- title:
--   Shift: norm le one of
-- statement:
--   The Shift construction uses the norm le one of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ConstantCoeffShiftS.lean#L37-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ConstantCoeffShiftS.lean#L37-L40

import Mathlib
import Definitions.hex_99.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmLatticeCommutatorPairingPowEqOneOfGoodLift
import Definitions.hex_24.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ConstantCoeffShiftS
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

theorem GlobalTheory.MomOne.Shift.norm_le_one_of {ζ : ℂ_[q]} (h : ‖ζ - 1‖ < 1) : ‖ζ‖ ≤ 1 := by sorry
