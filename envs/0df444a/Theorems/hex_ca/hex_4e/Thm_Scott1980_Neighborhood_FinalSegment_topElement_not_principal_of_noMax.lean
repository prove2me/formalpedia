-- Prove2me | Theorems.hex_ca.hex_4e.Thm_Scott1980_Neighborhood_FinalSegment_topElement_not_principal_of_noMax
-- name    : Scott1980.Neighborhood.FinalSegment.topElement_not_principal_of_noMax
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:32:09.901421+00:00
-- url     : https://prove2.me/theorems/ca4e03ac-d9a1-43b8-ab87-598491ce6f3c
-- title:
--   Final Segment: top Element not principal of no Max
-- statement:
--   **Exercise 1.25 — not all elements are finite.** If `Δ` has *no greatest element* (e.g.
--   `Δ = ℕ = ω`), the total element `topElement` is not a principal filter `↑(Ici a)`: pick `b > a`,
--   then `Ici b ∈ topElement` but `Ici a ⊄ Ici b`. So `|𝒟|` has a non-finite (limit) element.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise125.lean#L219-L226
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise125.lean#L219-L226

import Definitions.hex_55.hex_74.Def_Scott1980_Neighborhood_Basic
import Mathlib.Order.UpperLower.Basic
import Mathlib.Order.Bounds.Basic
import Mathlib.Tactic
import Definitions.hex_fc.hex_6d.Def_Scott1980_Neighborhood_Exercise125
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Scott1980.Neighborhood.FinalSegment
open NeighborhoodSystem
variable {Δ : Type*} [LinearOrder Δ] [Nonempty Δ]
variable [WellFoundedLT Δ]
omit [WellFoundedLT Δ]

theorem Scott1980.Neighborhood.FinalSegment.topElement_not_principal_of_noMax (hnomax : ∀ a : Δ, ∃ b, a < b) (a : Δ) :
    topElement ≠ (finalSegmentSystem Δ).principal (Ici_mem a) := by sorry
