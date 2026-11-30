-- Prove2me | Theorems.hex_b3.hex_32.Thm_GlobalTheory_HodgeConjLength_span_image_span
-- name    : GlobalTheory.HodgeConjLength.span_image_span
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T10:25:17.143682+00:00
-- url     : https://prove2.me/theorems/b3321d52-65d1-57ea-b719-c3f2ab79264a
-- title:
--   Hodge Conj Length: span image span
-- statement:
--   The Hodge Conj Length construction uses the span image span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SemilinearRankComparison.lean#L181-L189
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SemilinearRankComparison.lean#L181-L189

import Mathlib
import Definitions.hex_d1.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemilinearRankComparison
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module Submodule
open GlobalTheory GlobalTheory.HodgeConjLength
variable {R : Type} [CommRing R] {σ : R →+* R} {A B : Type} [AddCommGroup A]
  [Module R A] [AddCommGroup B] [Module R B]

theorem GlobalTheory.HodgeConjLength.span_image_span (i : A →ₛₗ[σ] B) (S : Set A) :
    span R (i '' (span R S : Set A)) = span R (i '' S) := by sorry
