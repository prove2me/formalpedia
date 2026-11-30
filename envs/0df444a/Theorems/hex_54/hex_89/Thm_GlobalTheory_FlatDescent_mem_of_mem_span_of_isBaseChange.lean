-- Prove2me | Theorems.hex_54.hex_89.Thm_GlobalTheory_FlatDescent_mem_of_mem_span_of_isBaseChange
-- name    : GlobalTheory.FlatDescent.mem_of_mem_span_of_isBaseChange
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T10:34:52.171636+00:00
-- url     : https://prove2.me/theorems/54898fc7-9297-48e0-b4b4-702a50af868b
-- title:
--   Flat Descent: mem of mem span of is Base Change
-- statement:
--   The Flat Descent construction uses the mem of mem span of is Base Change property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemOfMemSpanRingOfIntegersMapNumberField.lean#L7-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemOfMemSpanRingOfIntegersMapNumberField.lean#L7-L32

import Mathlib
import Definitions.hex_d8.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemOfMemSpanRingOfIntegersMapNumberField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open scoped TensorProduct
open GlobalTheory GlobalTheory.FlatDescent

theorem GlobalTheory.FlatDescent.mem_of_mem_span_of_isBaseChange {A B M M' : Type} [CommRing A] [CommRing B] [Algebra A B]
    [Module.FaithfullyFlat A B] [AddCommGroup M] [Module A M] [AddCommGroup M'] [Module A M']
    [Module B M'] [IsScalarTower A B M'] {f : M →ₗ[A] M'} (hf : IsBaseChange B f)
    (N : Submodule A M) (w : M) (hw : f w ∈ Submodule.span B (f '' (N : Set M))) : w ∈ N := by sorry
