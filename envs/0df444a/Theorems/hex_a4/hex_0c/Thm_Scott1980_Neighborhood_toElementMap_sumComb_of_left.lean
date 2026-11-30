-- Prove2me | Theorems.hex_a4.hex_0c.Thm_Scott1980_Neighborhood_toElementMap_sumComb_of_left
-- name    : Scott1980.Neighborhood.toElementMap_sumComb_of_left
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:30:25.766349+00:00
-- url     : https://prove2.me/theorems/a40cd1ad-1923-50ff-af0c-057bcfeba8fe
-- title:
--   Neighborhood: to Element Map sum Comb of left
-- statement:
--   **On a "left" point** (`jPlus x` reaches the left copy), `sumComb a b` evaluates to Scott's
--   literal `i₊∘in₀∘a∘out₀` formula.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Proposition810.lean#L288-L308
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Proposition810.lean#L288-L308

import Definitions.hex_0e.hex_dc.Def_Scott1980_Neighborhood_Definition89
import Definitions.hex_3a.hex_02.Def_Scott1980_Neighborhood_Definition83
import Definitions.hex_34.hex_44.Def_Scott1980_Neighborhood_Theorem69
import Definitions.hex_e2.hex_cf.Def_Scott1980_Neighborhood_Proposition810
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap Exercise326
variable {α β : Type*} {D : NeighborhoodSystem α} {E : NeighborhoodSystem β}

theorem Scott1980.Neighborhood.toElementMap_sumComb_of_left {a b : ApproximableMap U U} {x : U.Element}
    (hL : ∃ X, U.mem X ∧ (jPlus.toElementMap x).mem (inj₀ X)) :
    (sumComb a b).toElementMap x =
      iPlus.toElementMap ((inMap₀ (h₀ := U_mem_nonempty) (h₁ := U_mem_nonempty)).toElementMap
        (a.toElementMap ((outMap₀ (h₀ := U_mem_nonempty) (h₁ := U_mem_nonempty)).toElementMap
          (jPlus.toElementMap x)))) := by sorry
