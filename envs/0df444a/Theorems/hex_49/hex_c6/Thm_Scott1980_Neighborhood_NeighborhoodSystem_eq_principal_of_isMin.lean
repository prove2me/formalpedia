-- Prove2me | Theorems.hex_49.hex_c6.Thm_Scott1980_Neighborhood_NeighborhoodSystem_eq_principal_of_isMin
-- name    : Scott1980.Neighborhood.NeighborhoodSystem.eq_principal_of_isMin
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T03:53:44.595057+00:00
-- url     : https://prove2.me/theorems/49c67744-9384-5398-87cc-530fcd72c142
-- title:
--   Neighborhood System: eq principal of is Min
-- statement:
--   **Factoid 1.8b (Scott 1981, PRG-19) — "Examples 1.2–1.5 revisited".** "Any explicitly given
--   filter `x` is principal … the minimal `X ∈ x` tells us all we need to know." Stated honestly: if
--   the filter `x` has a `⊆`-minimum member `X` (one contained in every member of `x`), then `x` is
--   exactly the principal filter `↑X`. In a *finite* system every filter has such a minimum (the
--   intersection of its finitely many members, itself in `x` by closure), so every element is
--   principal; that finiteness step is the only classical ingredient and is left implicit here — this
--   constructive core captures the content.
--
--   `⊆`: any `Z ∈ x` satisfies `X ⊆ Z` by minimality, so `Z ∈ ↑X`. `⊇`: `Z ∈ ↑X` means `Z ∈ 𝒟` and
--   `X ⊆ Z`, so `Z ∈ x` by upward closure from `X ∈ x`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Basic.lean#L445-L453
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Basic.lean#L445-L453

import Mathlib.Data.Set.Basic
import Mathlib.Order.Hom.Basic
import Definitions.hex_55.hex_74.Def_Scott1980_Neighborhood_Basic
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Scott1980.Neighborhood.NeighborhoodSystem
variable {α : Type*} (V : NeighborhoodSystem α)

theorem Scott1980.Neighborhood.NeighborhoodSystem.eq_principal_of_isMin (x : V.Element) {X : Set α} (hX : x.mem X)
    (hmin : ∀ Y, x.mem Y → X ⊆ Y) : x = V.principal (x.sub hX) := by sorry
