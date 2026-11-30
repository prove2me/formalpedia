-- Prove2me | Theorems.hex_a2.hex_00.Thm_Scott1980_Neighborhood_Proposition77_pairSharp_isComputable
-- name    : Scott1980.Neighborhood.Proposition77.pairSharp_isComputable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:22:36.14757+00:00
-- url     : https://prove2.me/theorems/a2001171-cb3d-57ee-814a-83f0ec1d53a6
-- title:
--   Proposition77: pair Sharp is Computable
-- statement:
--   **Exercise 7.17 (Scott 1981, PRG-19) — the pairing `pair : D^§ × D^§ → D^§` is computable.**
--   Its index relation is exactly `V_{2·⟨a,b⟩+2} ⊆ V_k`, a recursive slice of `D^§`'s inclusion decider
--   (`dsharpPresentation.incl_computable`) reindexed by the primitive-recursive node map
--   `s ↦ ⟨2·(p s)+2, q s⟩`, hence r.e.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise717.lean#L244-L257
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise717.lean#L244-L257

import Definitions.hex_16.hex_f5.Def_Scott1980_Neighborhood_Combinators77
import Definitions.hex_f7.hex_08.Def_Scott1980_Neighborhood_Theorem74
import Definitions.hex_8b.hex_48.Def_Scott1980_Neighborhood_Exercise717
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive ApproximableMap Example61
variable {α : Type*}
open Scott1980.Neighborhood.Proposition77
variable {D : NeighborhoodSystem α} (hD : ∀ X, D.mem X → X.Nonempty)

theorem Scott1980.Neighborhood.Proposition77.pairSharp_isComputable (P : ComputablePresentation D) :
    IsComputableMap (prodPresentation (dsharpPresentation P hD) (dsharpPresentation P hD))
      (dsharpPresentation P hD) (pairSharpMap hD) := by sorry
