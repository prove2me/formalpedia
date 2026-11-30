-- Prove2me | Theorems.hex_bf.hex_bd.Thm_GlobalTheory_sum_adjugate_traceMatrix_embeddings
-- name    : GlobalTheory.sum_adjugate_traceMatrix_embeddings
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T12:42:26.25479+00:00
-- url     : https://prove2.me/theorems/bfbdb812-c0bc-4e5e-a17c-1460cecaa6f2
-- title:
--   Global Theory: sum adjugate trace Matrix embeddings
-- statement:
--   The Global Theory construction uses the sum adjugate trace Matrix embeddings property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnramifiedEmbeddingsSeparatingCombination.lean#L31-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnramifiedEmbeddingsSeparatingCombination.lean#L31-L68

import Mathlib
import Definitions.hex_cd.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnramifiedEmbeddingsSeparatingCombination
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open GlobalTheory
open Classical

theorem GlobalTheory.sum_adjugate_traceMatrix_embeddings (E : Type) [Field E] [NumberField E]
    (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosed Ω] (σ φ : E →ₐ[ℚ] Ω) :
    ∑ j, (∑ k, ((Algebra.traceMatrix ℤ (RingOfIntegers.basis E)).adjugate j k : Ω)
        * σ (RingOfIntegers.basis E k : E)) * φ (RingOfIntegers.basis E j : E)
      = if φ = σ then (discr E : Ω) else 0 := by sorry
