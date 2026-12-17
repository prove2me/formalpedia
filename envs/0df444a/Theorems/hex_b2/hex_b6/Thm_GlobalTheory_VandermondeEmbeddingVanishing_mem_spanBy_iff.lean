-- Prove2me | Theorems.hex_b2.hex_b6.Thm_GlobalTheory_VandermondeEmbeddingVanishing_mem_spanBy_iff
-- name    : GlobalTheory.VandermondeEmbeddingVanishing.mem_spanBy_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T04:22:33.875486+00:00
-- url     : https://prove2.me/theorems/b2b6137c-da1b-56af-aa5f-715e9ba54148
-- title:
--   Vandermonde Embedding Vanishing: mem span By iff
-- statement:
--   The Vandermonde Embedding Vanishing construction uses the mem span By iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EqZeroOfEmbeddings.lean#L49-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EqZeroOfEmbeddings.lean#L49-L58

import Mathlib
import Definitions.hex_94.hex_66.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SubsetSpanBy
import Definitions.hex_03.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfEmbeddings
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
open GlobalTheory GlobalTheory.VandermondeEmbeddingVanishing

theorem GlobalTheory.VandermondeEmbeddingVanishing.mem_spanBy_iff {R F : Type} [CommRing R] [CommRing F] [Algebra R F] (S : Set F) (x : F) :
    x ∈ GlobalTheory.Desc.spanBy (algebraMap R F) S ↔ x ∈ Submodule.span R S := by sorry
