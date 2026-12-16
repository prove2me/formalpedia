-- Prove2me | Theorems.hex_55.hex_d7.Thm_Sublemma_MO_mo_283633_v2
-- name    : Sublemma.MO.mo_283633_v2
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-16T21:03:33.248001+00:00
-- url     : https://prove2.me/theorems/55d7ad7d-5353-5d56-98ed-5d7834bd886b
-- title:
--   An identity bimonad preserving finite limits and colimits
-- statement:
--   On the category of types in any universe, construct a bimonad whose underlying functor preserves finite limits and colimits and whose precomposition and postcomposition functors on endofunctors preserve equalizers.
-- source:
--   https://mathoverflow.net/questions/283633

import Mathlib.CategoryTheory.Monad.Basic
import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
import Mathlib.CategoryTheory.Limits.Types.Equalizers
import Definitions.hex_79.hex_73.Def_Sublemma_Defs_mo_283633

set_option autoImplicit false

open Sublemma.Defs.mo_283633
open CategoryTheory CategoryTheory.Limits
universe u

namespace Sublemma.MO
theorem mo_283633_v2 : ∃ B : Bimonad (Type u),
    PreservesFiniteLimits B.toFunctor ∧ PreservesFiniteColimits B.toFunctor ∧
    PreservesLimitsOfShape WalkingParallelPair
      ((Functor.whiskeringLeft (Type u) (Type u) (Type u)).obj B.toFunctor) ∧
    PreservesLimitsOfShape WalkingParallelPair
      ((Functor.whiskeringRight (Type u) (Type u) (Type u)).obj B.toFunctor) := by sorry
end Sublemma.MO
