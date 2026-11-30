-- Prove2me | Theorems.hex_68.hex_e5.Thm_GlobalTheory_mem_idealTransform_of_forall_smul_mem
-- name    : GlobalTheory.mem_idealTransform_of_forall_smul_mem
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T01:45:48.942944+00:00
-- url     : https://prove2.me/theorems/68e563a8-bc4f-410b-b72d-f3bd05a10e61
-- title:
--   Global Theory: mem ideal Transform of forall smul mem
-- statement:
--   The Global Theory construction uses the mem ideal Transform of forall smul mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemIdealTransformOfForallSmulMem.lean#L30-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemIdealTransformOfForallSmulMem.lean#L30-L43

import Mathlib
import Definitions.hex_e0.hex_9b.Def_ReciprocityTheory_CommutativeAlgebra_CohenMacaulay_ModDepthGE
import Definitions.hex_b1.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemIdealTransformOfForallSmulMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing TensorProduct Pointwise
open GlobalTheory

theorem GlobalTheory.mem_idealTransform_of_forall_smul_mem {S : Type} [CommRing S] [IsNoetherianRing S]
    {I : Ideal S} {A : Type} [CommRing A] [Algebra S A] (z : FractionRing S ⊗[S] A)
    (h : ∀ a ∈ I, a • z ∈ idealTransform S I A) : z ∈ idealTransform S I A := by sorry
