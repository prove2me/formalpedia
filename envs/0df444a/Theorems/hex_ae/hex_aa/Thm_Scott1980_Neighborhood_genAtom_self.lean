-- Prove2me | Theorems.hex_ae.hex_aa.Thm_Scott1980_Neighborhood_genAtom_self
-- name    : Scott1980.Neighborhood.genAtom_self
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T03:47:12.781019+00:00
-- url     : https://prove2.me/theorems/aeaa0002-181e-569f-9ef0-e8fe83111bc1
-- title:
--   Neighborhood: gen Atom self
-- statement:
--   **Self-atom membership**: any `x ∈ M` lies in its own canonical atom (built from the
--   sign sequence `δ := fun k => decide (x ∈ Z k)`), at every depth `n`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88.lean#L161-L170
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88.lean#L161-L170

import Definitions.hex_41.hex_25.Def_Scott1980_Neighborhood_Definition87
import Mathlib.Data.Fintype.Pi
import Definitions.hex_86.hex_a7.Def_Scott1980_Neighborhood_Theorem88
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem
variable {α : Type*}
open Classical

theorem Scott1980.Neighborhood.genAtom_self {β : Type*} (Z : ℕ → Set β) (M : Set β) {x : β} (hx : x ∈ M) :
    ∀ n, x ∈ genAtom Z M (fun k => decide (x ∈ Z k)) n := by sorry
