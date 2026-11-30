-- Prove2me | Theorems.hex_9b.hex_df.Thm_Scott1980_Neighborhood_toElementMap_aSharp
-- name    : Scott1980.Neighborhood.toElementMap_aSharp
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:56:46.015146+00:00
-- url     : https://prove2.me/theorems/9bdfb9bc-7369-414d-9b4f-ff84e2e10cc3
-- title:
--   Neighborhood: to Element Map a Sharp
-- statement:
--   **`a§`, unfolded one step through the `U§ ⊴ U` projection pair.** Mirrors
--   `Proposition810.lean`'s `toElementMap_prodComb`/`toElementMap_arrowComb` pattern.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise821.lean#L457-L461
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise821.lean#L457-L461

import Definitions.hex_37.hex_2c.Def_Scott1980_Neighborhood_Exercise717Part2
import Definitions.hex_0e.hex_dc.Def_Scott1980_Neighborhood_Definition89
import Definitions.hex_e2.hex_cf.Def_Scott1980_Neighborhood_Proposition810
import Definitions.hex_df.hex_33.Def_Scott1980_Neighborhood_Proposition810b
import Definitions.hex_9a.hex_3a.Def_Scott1980_Neighborhood_Lemma615
import Definitions.hex_fb.hex_5c.Def_Scott1980_Neighborhood_Exercise821
import Theorems.hex_40.hex_3d.Thm_Scott1980_Neighborhood_Isomorphic_prod

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap Example61 Proposition77 Exercise717 Exercise510
variable {α β : Type*} {D : NeighborhoodSystem α} {E : NeighborhoodSystem β}
variable {hD : ∀ X, D.mem X → X.Nonempty}
variable {u : ApproximableMap D E} {v : ApproximableMap (prod E E) E}

theorem Scott1980.Neighborhood.toElementMap_aSharp (a : ApproximableMap U U) (x : U.Element) :
    (aSharp a).toElementMap x
      = iSharp.toElementMap ((aSharpInner a).toElementMap (jSharp.toElementMap x)) := by sorry
