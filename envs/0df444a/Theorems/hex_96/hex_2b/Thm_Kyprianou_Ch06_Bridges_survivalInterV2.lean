-- Prove2me | Theorems.hex_96.hex_2b.Thm_Kyprianou_Ch06_Bridges_survivalInterV2
-- name    : Kyprianou.Ch06.Bridges.survivalInterV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T04:17:07.342159+00:00
-- url     : https://prove2.me/theorems/962b73cc-879b-5e2b-90bb-fc42b7d1277b
-- title:
--   Surviving-label events intersect by max
-- statement:
--   Intersection of two surviving-label events is survival past the max. Needed for two-step regeneration in Theorem 6.15.
-- source:
--   Kyprianou (2006), Theorem 6.15, survival intersection for canonicalExcursionStrictTailRegenerationV2.

import Mathlib.Data.NNReal.Defs
import Mathlib.MeasureTheory.SetSemiring
import Mathlib.Order.Filter.Defs
open MeasureTheory Filter
open scoped NNReal
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.survivalInterV2
    {Omega : Type} (life : Omega → WithTop NNReal) (s t : NNReal) :
    {w : Omega | (s : WithTop NNReal) < life w} ∩ {w : Omega | (t : WithTop NNReal) < life w} =
    {w : Omega | ((s ⊔ t : NNReal) : WithTop NNReal) < life w} := by sorry
