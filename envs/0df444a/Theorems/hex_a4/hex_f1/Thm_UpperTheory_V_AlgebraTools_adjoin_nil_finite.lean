-- Prove2me | Theorems.hex_a4.hex_f1.Thm_UpperTheory_V_AlgebraTools_adjoin_nil_finite
-- name    : UpperTheory.V.AlgebraTools.adjoin_nil_finite
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T02:28:11.914292+00:00
-- url     : https://prove2.me/theorems/a4f145eb-7522-4047-b27f-935e9f512d7b
-- title:
--   Algebra Tools: adjoin nil finite
-- statement:
--   The Algebra Tools construction uses the adjoin nil finite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/AdjoinNilFinite.lean#L5-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/AdjoinNilFinite.lean#L5-L59

import Mathlib
import Definitions.hex_97.hex_48.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_AdjoinNilFinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial Matrix IsLocalRing TensorProduct

theorem UpperTheory.V.AlgebraTools.adjoin_nil_finite :
    ∀ {A G : Type} [CommRing A] [IsLocalRing A] [CommRing G] [Algebra A G] [Nontrivial G] (P : Submodule A G), P.FG → (∀ y ∈ P, ∃ a : A, IsNilpotent (y - algebraMap A G a)) → Module.Finite A (Algebra.adjoin A (P : Set G)) ∧ IsLocalRing (Algebra.adjoin A (P : Set G)) ∧ ∀ y ∈ Algebra.adjoin A (P : Set G), ∃ a : A, IsNilpotent (y - algebraMap A G a) := by sorry
