-- Prove2me | Theorems.hex_c2.hex_2a.Thm_GlobalTheory_ReducedInvolutionNormClass_crt
-- name    : GlobalTheory.ReducedInvolutionNormClass.crt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T12:38:07.747055+00:00
-- url     : https://prove2.me/theorems/c22a9a10-fa39-444e-9f03-b17eb9a3253b
-- title:
--   Reduced Involution Norm Class: crt
-- statement:
--   The Reduced Involution Norm Class construction uses the crt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormClassFiniteOfReducedRatAlgebra.lean#L70-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormClassFiniteOfReducedRatAlgebra.lean#L70-L75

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

theorem GlobalTheory.ReducedInvolutionNormClass.crt (c : MaximalSpectrum E → E) : ∃ u : E, ∀ I : MaximalSpectrum E, u - c I ∈ I.asIdeal := by sorry
