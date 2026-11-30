-- Prove2me | Theorems.hex_b9.hex_4d.Thm_GlobalTheory_ExistsHW_exists_eig
-- name    : GlobalTheory.ExistsHW.exists_eig
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T13:34:47.168055+00:00
-- url     : https://prove2.me/theorems/b94deea6-ab67-5878-8a00-705e11fac005
-- title:
--   Exists HW: exists eig
-- statement:
--   The Exists HW construction uses the exists eig property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsHighestWeightVectorOfKStable.lean#L30-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsHighestWeightVectorOfKStable.lean#L30-L34

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_7b.hex_e8.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_HeckeCharacterParameters
import Definitions.hex_96.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SameBlockOfPosC
import Definitions.hex_c2.hex_14.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HighestWeightTensor
import Definitions.hex_36.hex_77.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsHighestWeightVectorOfKStable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH
open GlobalTheory GlobalTheory.ExistsHW
open GlobalTheory.TensorHW
variable {V : Type*} [AddCommGroup V] [Module ℂ V]

theorem GlobalTheory.ExistsHW.exists_eig (f : Module.End ℂ V) (N : Submodule ℂ V) [FiniteDimensional ℂ N] (hN : N ≠ ⊥)
    (hf : ∀ x ∈ N, f x ∈ N) : ∃ t, N ⊓ f.eigenspace t ≠ ⊥ := by sorry
