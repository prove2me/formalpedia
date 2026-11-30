-- Prove2me | Theorems.hex_b9.hex_b8.Thm_Scott1980_Neighborhood_Exercise811_not_isFinitary_a
-- name    : Scott1980.Neighborhood.Exercise811.not_isFinitary_a
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:42:30.153833+00:00
-- url     : https://prove2.me/theorems/b9b8080d-9181-5ce9-a740-7428a54b2f00
-- title:
--   Exercise811: not is Finitary a
-- statement:
--   **Exercise 8.11 (conclusion).** `a` is *not* finitary: were it, its fixed-point set — order
--   isomorphic to `Set.Icc (0:ℝ) 1` via `fixOrderIso` — would also be order isomorphic to some `F.Element`,
--   which is algebraic (`eq_iSupDirected_principal`); but every principal approximant of `g ⟨1,_,_⟩`
--   would then be compact, hence (`not_isCompactElt_pos`) equal to `g ⟨0,_,_⟩`, forcing
--   `g ⟨1,_,_⟩ = g ⟨0,_,_⟩` — contradicting injectivity of `g` at `1 ≠ 0`. Exactly Scott's hint: aside
--   from `⊥`, `{x ∣ x = a(x)}` has no finite elements, so it cannot be algebraic unless it is trivial.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise811.lean#L500-L536
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise811.lean#L500-L536

import Definitions.hex_ab.hex_ed.Def_Scott1980_Neighborhood_Theorem85
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Order.Bounds.OrderIso
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Definitions.hex_bf.hex_8b.Def_Scott1980_Neighborhood_Exercise811
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise811
open NeighborhoodSystem ApproximableMap

theorem Scott1980.Neighborhood.Exercise811.not_isFinitary_a : ¬ IsFinitary a := by sorry
