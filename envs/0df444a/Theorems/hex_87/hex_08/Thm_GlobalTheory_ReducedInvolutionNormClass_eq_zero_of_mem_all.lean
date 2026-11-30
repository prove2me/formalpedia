-- Prove2me | Theorems.hex_87.hex_08.Thm_GlobalTheory_ReducedInvolutionNormClass_eq_zero_of_mem_all
-- name    : GlobalTheory.ReducedInvolutionNormClass.eq_zero_of_mem_all
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T12:38:19.418909+00:00
-- url     : https://prove2.me/theorems/87088762-43f6-4476-a39d-85c2795a5e9b
-- title:
--   Reduced Involution Norm Class: eq zero of mem all
-- statement:
--   The Reduced Involution Norm Class construction uses the eq zero of mem all property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormClassFiniteOfReducedRatAlgebra.lean#L77-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormClassFiniteOfReducedRatAlgebra.lean#L77-L80

import Mathlib
import Definitions.hex_6e.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormClassFiniteOfReducedRatAlgebra
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Classical
open GlobalTheory
open GlobalTheory.ReducedInvolutionNormClass
variable {E : Type} [CommRing E] [Algebra ℚ E] [FiniteDimensional ℚ E]
variable [IsReduced E]

theorem GlobalTheory.ReducedInvolutionNormClass.eq_zero_of_mem_all (x : E) (h : ∀ I : MaximalSpectrum E, x ∈ I.asIdeal) : x = 0 := by sorry
