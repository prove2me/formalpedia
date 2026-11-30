-- Prove2me | Theorems.hex_92.hex_e4.Thm_GlobalTheory_BlockReps_shift
-- name    : GlobalTheory.BlockReps.shift
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T09:25:08.030081+00:00
-- url     : https://prove2.me/theorems/92e443d7-6d00-4a93-9f9b-0cebd644f1fb
-- title:
--   Block Reps: shift
-- statement:
--   The Block Reps construction uses the shift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GlBlockFiniteDimModuleStructure.lean#L98-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GlBlockFiniteDimModuleStructure.lean#L98-L108

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_14.hex_86.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFockIPOfFockData
import Definitions.hex_c2.hex_14.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HighestWeightTensor
import Definitions.hex_06.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GlBlockFiniteDimModuleStructure
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.TensorHW
noncomputable section
open GlobalTheory GlobalTheory.BlockReps
variable {p q : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] {act : Mat p q →ₗ[ℂ] Module.End ℂ V}

theorem GlobalTheory.BlockReps.shift (hL : IsKLieAct act) {a b : Ix p q} (hab : sameBlock a b) {μ : Ix p q → ℚ} {x : V}
    (hx : x ∈ wtSub act μ) : act (Eab a b) x ∈ wtSub act (μ + root a b) := by sorry
