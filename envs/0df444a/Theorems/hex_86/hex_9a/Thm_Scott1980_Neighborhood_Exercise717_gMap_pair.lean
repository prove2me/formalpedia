-- Prove2me | Theorems.hex_86.hex_9a.Thm_Scott1980_Neighborhood_Exercise717_gMap_pair
-- name    : Scott1980.Neighborhood.Exercise717.gMap_pair
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:26:16.883841+00:00
-- url     : https://prove2.me/theorems/869a9db4-2538-42f7-a47e-2fd704902a86
-- title:
--   Exercise717: g Map pair
-- statement:
--   **`g(pair y z) = v(⟨g y, g z⟩)`.** The product summand folds via `v` applied to the recursive
--   results — the defining recursion of the catamorphism.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise717Part2.lean#L231-L247
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise717Part2.lean#L231-L247

import Definitions.hex_8b.hex_48.Def_Scott1980_Neighborhood_Exercise717
import Definitions.hex_76.hex_4f.Def_Scott1980_Neighborhood_Exercise510
import Definitions.hex_6d.hex_ed.Def_Scott1980_Neighborhood_Proposition77
import Definitions.hex_37.hex_2c.Def_Scott1980_Neighborhood_Exercise717Part2
import Theorems.hex_40.hex_3d.Thm_Scott1980_Neighborhood_Isomorphic_prod

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive ApproximableMap Example61 Exercise510 Proposition77
variable {α β : Type*} {D : NeighborhoodSystem α} {E : NeighborhoodSystem β}
open Scott1980.Neighborhood.Exercise717
variable {u : ApproximableMap D E} {v : ApproximableMap (prod E E) E}

theorem Scott1980.Neighborhood.Exercise717.gMap_pair (hD : ∀ X, D.mem X → X.Nonempty) (y z : (Dsharp D hD).Element) :
    (gMap u v hD).toElementMap (pairSharp D hD y z)
      = v.toElementMap (pair ((gMap u v hD).toElementMap y) ((gMap u v hD).toElementMap z)) := by sorry
