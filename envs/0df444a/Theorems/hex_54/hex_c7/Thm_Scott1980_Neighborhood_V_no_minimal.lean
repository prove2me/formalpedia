-- Prove2me | Theorems.hex_54.hex_c7.Thm_Scott1980_Neighborhood_V_no_minimal
-- name    : Scott1980.Neighborhood.V_no_minimal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T14:03:29.107137+00:00
-- url     : https://prove2.me/theorems/54c76041-f50f-5b27-b97b-e7b235b090dd
-- title:
--   Neighborhood: V no minimal
-- statement:
--   **Scott's remark after Definition 8.7, transplanted to `V`**: every `V`-neighbourhood splits
--   into two disjoint proper `V`-neighbourhoods. Refine to one level finer via `upsample`, which
--   duplicates every set bit `ℓ` of `m` into a matching pair `(ℓ, ℓ + 2^k)`; peeling off *one*
--   representative bit `ℓ₀` (witnessing `X`'s non-emptiness) leaves its twin `ℓ₀ + 2^k` behind, so the
--   "rest" is guaranteed non-empty regardless of how many other bits `m` had.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise812.lean#L231-L282
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise812.lean#L231-L282

import Definitions.hex_41.hex_25.Def_Scott1980_Neighborhood_Definition87
import Definitions.hex_ab.hex_ed.Def_Scott1980_Neighborhood_Theorem85
import Mathlib.Data.Nat.BitIndices
import Mathlib.Data.Nat.Bitwise
import Mathlib.Combinatorics.Colex
import Definitions.hex_a1.hex_53.Def_Scott1980_Neighborhood_Exercise812
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem

theorem Scott1980.Neighborhood.V_no_minimal {X : Set ℕ} (hX : V.mem X) :
    ∃ Y Z : Set ℕ, V.mem Y ∧ V.mem Z ∧ Y ∩ Z = ∅ ∧ Y ∪ Z = X ∧ Y ≠ X ∧ Z ≠ X := by sorry
