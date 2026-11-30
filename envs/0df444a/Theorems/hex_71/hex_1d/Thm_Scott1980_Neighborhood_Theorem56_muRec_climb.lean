-- Prove2me | Theorems.hex_71.hex_1d.Thm_Scott1980_Neighborhood_Theorem56_muRec_climb
-- name    : Scott1980.Neighborhood.Theorem56.muRec_climb
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T12:32:40.543134+00:00
-- url     : https://prove2.me/theorems/711def1f-1c7c-5abc-b045-d20d1a0d4cf6
-- title:
--   Theorem56: mu Rec climb
-- statement:
--   The search advances over a run of positive totals: if `f((n+i)^, m̂)` is a positive total for
--   all `i < k`, then `ḡ(n̂, m̂) = ḡ((n+k)^, m̂)`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem56.lean#L287-L301
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem56.lean#L287-L301

import Definitions.hex_f0.hex_1a.Def_Scott1980_Neighborhood_Example43
import Definitions.hex_be.hex_2e.Def_Scott1980_Neighborhood_Exercise326
import Definitions.hex_33.hex_ce.Def_Scott1980_Neighborhood_FunctionSpace
import Definitions.hex_86.hex_da.Def_Scott1980_Neighborhood_Theorem56
import Theorems.hex_05.hex_b6.Thm_Scott1980_Neighborhood_Example43_constLiftN_natElem
import Theorems.hex_b8.hex_2d.Thm_Scott1980_Neighborhood_Example43_predMap_bot
import Theorems.hex_cf.hex_38.Thm_Scott1980_Neighborhood_Example43_predMap_natElem_succ
import Theorems.hex_98.hex_0a.Thm_Scott1980_Neighborhood_Example43_predMap_natElem_zero
import Theorems.hex_ca.hex_85.Thm_Scott1980_Neighborhood_Example43_succMap_bot
import Theorems.hex_0e.hex_7e.Thm_Scott1980_Neighborhood_Example43_succMap_natElem
import Theorems.hex_ec.hex_79.Thm_Scott1980_Neighborhood_Example43_zeroMap_bot
import Theorems.hex_60.hex_4b.Thm_Scott1980_Neighborhood_Example43_zeroMap_natElem_succ
import Theorems.hex_9c.hex_6c.Thm_Scott1980_Neighborhood_Example43_zeroMap_natElem_zero

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Theorem56
open Scott1980.Neighborhood NeighborhoodSystem ApproximableMap
open Scott1980.Neighborhood.Example43 (N natElem zeroElt succMap predMap zeroMap
  succMap_natElem succMap_bot predMap_natElem_succ predMap_natElem_zero predMap_bot
  zeroMap_natElem_zero zeroMap_natElem_succ zeroMap_bot constLiftN constLiftN_natElem)
open Scott1980.Neighborhood.Exercise326 (cond)
variable (f : ApproximableMap (prod N N) N)

theorem Scott1980.Neighborhood.Theorem56.muRec_climb (m : ℕ) :
    ∀ (k n : ℕ), (∀ i < k, ∃ j, f.toElementMap (pair (natElem (n + i)) (natElem m)) = natElem (j + 1)) →
      (muRec f).toElementMap (pair (natElem n) (natElem m)) =
        (muRec f).toElementMap (pair (natElem (n + k)) (natElem m)) := by sorry
