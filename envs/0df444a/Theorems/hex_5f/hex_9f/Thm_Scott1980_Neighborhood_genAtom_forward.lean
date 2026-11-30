-- Prove2me | Theorems.hex_5f.hex_9f.Thm_Scott1980_Neighborhood_genAtom_forward
-- name    : Scott1980.Neighborhood.genAtom_forward
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T04:01:07.561235+00:00
-- url     : https://prove2.me/theorems/5f9f50f3-4ec4-45f1-aed5-56b91ac4f7ae
-- title:
--   Neighborhood: gen Atom forward
-- statement:
--   **Forward direction of atom membership**: if `x` lies in the depth-`n` atom for `δ`, then `δ`
--   records `x`'s membership pattern against `Z 0, …, Z (n-1)` exactly. (The converse, "self-atom
--   membership" for the canonical `δ` built from `x` itself, is `genAtom_self` below; together they
--   are all that is needed — no general "iff" characterization with explicit list/`Fin` indexing is
--   required anywhere in this file.)
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88.lean#L142-L156
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88.lean#L142-L156

import Definitions.hex_41.hex_25.Def_Scott1980_Neighborhood_Definition87
import Mathlib.Data.Fintype.Pi
import Definitions.hex_86.hex_a7.Def_Scott1980_Neighborhood_Theorem88
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem
variable {α : Type*}

theorem Scott1980.Neighborhood.genAtom_forward {β : Type*} {Z : ℕ → Set β} {M : Set β} {δ : ℕ → Bool} {n : ℕ}
    {x : β} (hx : x ∈ genAtom Z M δ n) : ∀ i < n, (δ i = true ↔ x ∈ Z i) := by sorry
