-- Prove2me | Theorems.hex_59.hex_25.Thm_Scott1980_Neighborhood_fixMap_eq_iSup
-- name    : Scott1980.Neighborhood.fixMap_eq_iSup
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T15:40:43.979117+00:00
-- url     : https://prove2.me/theorems/59253252-9d30-585b-8953-ebfe45e5ccec
-- title:
--   Neighborhood: fix Map eq i Sup
-- statement:
--   **Theorem 4.2(iii) (Scott 1981, PRG-19).** `fix(f) = ⊔ₙ fⁿ(⊥)` (as a directed union).
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem41.lean#L318-L324
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem41.lean#L318-L324

import Definitions.hex_33.hex_ce.Def_Scott1980_Neighborhood_FunctionSpace
import Definitions.hex_5f.hex_c5.Def_Scott1980_Neighborhood_ApproximableExercises
import Definitions.hex_b8.hex_6a.Def_Scott1980_Neighborhood_Theorem41
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
variable {α : Type*} {V : NeighborhoodSystem α}
open ApproximableMap

theorem Scott1980.Neighborhood.fixMap_eq_iSup (V : NeighborhoodSystem α) (φ : (funSpace V V).Element) :
    (fixMap V).toElementMap φ =
      NeighborhoodSystem.iSupDirected ((toApproxMap φ).iterElem)
        (fun i j => ⟨max i j, iterElem_mono _ (le_max_left i j),
          iterElem_mono _ (le_max_right i j)⟩) := by sorry
