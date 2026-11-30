-- Prove2me | Theorems.hex_82.hex_b2.Thm_GlobalTheory_BlockReps_unitK_comm
-- name    : GlobalTheory.BlockReps.unitK_comm
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T21:31:41.888339+00:00
-- url     : https://prove2.me/theorems/82b2a34c-b69a-58b7-be55-43caee1e3311
-- title:
--   Block Reps: unit K comm
-- statement:
--   The Block Reps construction uses the unit K comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GlBlockFiniteDimModuleStructure.lean#L262-L291
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GlBlockFiniteDimModuleStructure.lean#L262-L291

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

theorem GlobalTheory.BlockReps.unitK_comm (hL : IsKLieAct act) {a b : Ix p q} (hab : sameBlock a b) (c d : Ix p q) :
    act (Eab a b) * unitK act c d - unitK act c d * act (Eab a b) =
      (if b = c then unitK act a d else 0) - (if d = a then unitK act c b else 0) := by sorry
