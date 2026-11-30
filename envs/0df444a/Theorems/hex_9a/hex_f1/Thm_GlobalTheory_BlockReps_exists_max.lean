-- Prove2me | Theorems.hex_9a.hex_f1.Thm_GlobalTheory_BlockReps_exists_max
-- name    : GlobalTheory.BlockReps.exists_max
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T13:19:30.77469+00:00
-- url     : https://prove2.me/theorems/9af19774-5ab0-436d-b05f-9929ba181f22
-- title:
--   Block Reps: exists max
-- statement:
--   The Block Reps construction uses the exists max property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GlBlockFiniteDimModuleStructure.lean#L185-L199
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GlBlockFiniteDimModuleStructure.lean#L185-L199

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

theorem GlobalTheory.BlockReps.exists_max (hL : IsKLieAct act) {W : Submodule ℂ V} [FiniteDimensional ℂ W] (hW : KStable act W)
    (S : Submodule ℂ V) (P : (Ix p q → ℚ) → Prop)
    (hP : ∀ μ a b, posC a b → P μ → P (μ + root a b))
    (h : ∃ μ, P μ ∧ ¬ W ⊓ wtSub act μ ≤ S) :
    ∃ μ, P μ ∧ ¬ W ⊓ wtSub act μ ≤ S ∧
      ∀ x ∈ W ⊓ wtSub act μ, ∀ a b, posC a b → act (Eab a b) x ∈ S := by sorry
