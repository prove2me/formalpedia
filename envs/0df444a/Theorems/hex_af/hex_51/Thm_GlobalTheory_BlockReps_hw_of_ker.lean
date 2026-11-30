-- Prove2me | Theorems.hex_af.hex_51.Thm_GlobalTheory_BlockReps_hw_of_ker
-- name    : GlobalTheory.BlockReps.hw_of_ker
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T21:31:55.741161+00:00
-- url     : https://prove2.me/theorems/af51ab4b-96ec-54aa-a248-da233cfee962
-- title:
--   Block Reps: hw of ker
-- statement:
--   The Block Reps construction uses the hw of ker property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GlBlockFiniteDimModuleStructure.lean#L399-L416
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GlBlockFiniteDimModuleStructure.lean#L399-L416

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

theorem GlobalTheory.BlockReps.hw_of_ker (hL : IsKLieAct act) {W : Submodule ℂ V} [FiniteDimensional ℂ W] (hW : KStable act W)
    {μ : Ix p q → ℚ} (hμ : ∀ a b, posC a b → ∃ k : ℕ, μ a - μ b = k) {x : V}
    (hx : x ∈ W ⊓ wtSub act μ) {n : ℕ}
    (hk : x ∈ LinearMap.ker ((casK act - ((casVal μ : ℚ) : ℂ) • 1) ^ n)) : x ∈ hwSub act μ := by sorry
