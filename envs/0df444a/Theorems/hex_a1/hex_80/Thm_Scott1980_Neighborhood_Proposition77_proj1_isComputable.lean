-- Prove2me | Theorems.hex_a1.hex_80.Thm_Scott1980_Neighborhood_Proposition77_proj1_isComputable
-- name    : Scott1980.Neighborhood.Proposition77.proj1_isComputable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:23:03.449443+00:00
-- url     : https://prove2.me/theorems/a1803d85-db57-5537-8150-087d6cd7cb6e
-- title:
--   Proposition77: proj1 is Computable
-- statement:
--   **Exercise 7.17 (Scott 1981, PRG-19) — `proj₁` is computable.**
--   `V_m proj₁ V_k ↔ k = 0 ∨ (m even, m ≠ 0, V_{q(m/2-1)} ⊆ V_k)`: a disjunction of the equality and
--   inclusion deciders with primitive-recursive parity/right-child reindexings, hence r.e.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise717.lean#L153-L170
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise717.lean#L153-L170

import Definitions.hex_16.hex_f5.Def_Scott1980_Neighborhood_Combinators77
import Definitions.hex_f7.hex_08.Def_Scott1980_Neighborhood_Theorem74
import Definitions.hex_8b.hex_48.Def_Scott1980_Neighborhood_Exercise717
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive ApproximableMap Example61
variable {α : Type*}
open Scott1980.Neighborhood.Proposition77
variable {D : NeighborhoodSystem α} (hD : ∀ X, D.mem X → X.Nonempty)

theorem Scott1980.Neighborhood.Proposition77.proj1_isComputable (P : ComputablePresentation D) :
    IsComputableMap (dsharpPresentation P hD) (dsharpPresentation P hD) (proj1Map hD) := by sorry
