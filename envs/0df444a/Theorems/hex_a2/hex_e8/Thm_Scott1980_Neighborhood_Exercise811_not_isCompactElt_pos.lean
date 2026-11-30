-- Prove2me | Theorems.hex_a2.hex_e8.Thm_Scott1980_Neighborhood_Exercise811_not_isCompactElt_pos
-- name    : Scott1980.Neighborhood.Exercise811.not_isCompactElt_pos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T14:00:58.411826+00:00
-- url     : https://prove2.me/theorems/a2e813bb-daeb-59d6-a7fd-e624c5b769cc
-- title:
--   Exercise811: not is Compact Elt pos
-- statement:
--   **No point `g ⟨t,_,_⟩` with `t > 0` is compact**, for *any* neighbourhood system `F` and order
--   isomorphism `g : Set.Icc (0:ℝ) 1 ≃o F.Element`: the directed family `{g ⟨s,_,_⟩ ∣ 0 ≤ s < t}` has
--   supremum exactly `g ⟨t,_,_⟩` (`isLUB_Ico` transported through `g`), yet `g ⟨t,_,_⟩` sits strictly
--   above every member. This is Scott's hint made precise: aside from `⊥` (`t = 0`), `Set.Icc (0:ℝ) 1`
--   has no finite/compact elements.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise811.lean#L458-L492
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise811.lean#L458-L492

import Definitions.hex_ab.hex_ed.Def_Scott1980_Neighborhood_Theorem85
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Order.Bounds.OrderIso
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Definitions.hex_bf.hex_8b.Def_Scott1980_Neighborhood_Exercise811
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise811
open NeighborhoodSystem ApproximableMap

theorem Scott1980.Neighborhood.Exercise811.not_isCompactElt_pos {β : Type} {F : NeighborhoodSystem β}
    (g : Set.Icc (0 : ℝ) 1 ≃o F.Element) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (htpos : 0 < t) :
    ¬ IsCompactElt (g ⟨t, ht0, ht1⟩) := by sorry
