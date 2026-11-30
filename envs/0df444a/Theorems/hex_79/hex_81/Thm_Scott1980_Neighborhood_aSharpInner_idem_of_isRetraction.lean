-- Prove2me | Theorems.hex_79.hex_81.Thm_Scott1980_Neighborhood_aSharpInner_idem_of_isRetraction
-- name    : Scott1980.Neighborhood.aSharpInner_idem_of_isRetraction
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:53:44.846026+00:00
-- url     : https://prove2.me/theorems/7981b6a3-6ee0-5f02-aca0-fde33921c98b
-- title:
--   Neighborhood: a Sharp Inner idem of is Retraction
-- statement:
--   **Exercise 8.21(b)(2).** If `a` is a retraction (`a∘a = a`), so is its recursive extension
--   `aSharpInner a`: the specialization of `gMap_selfComp_eq_of_isRetraction` to `D := U`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise821.lean#L449-L453
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise821.lean#L449-L453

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

theorem Scott1980.Neighborhood.aSharpInner_idem_of_isRetraction {a : ApproximableMap U U} (ha : IsRetraction a) :
    IsRetraction (aSharpInner a) := by sorry
