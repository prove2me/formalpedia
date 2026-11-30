-- Prove2me | Theorems.hex_ae.hex_60.Thm_Scott1980_Neighborhood_Exercise619_NStarExpr_rooted
-- name    : Scott1980.Neighborhood.Exercise619.NStarExpr_rooted
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:23:09.296671+00:00
-- url     : https://prove2.me/theorems/ae60e0b8-5a61-52ec-972f-6210f011a8a6
-- title:
--   Exercise619: NStar Expr rooted
-- statement:
--   The Exercise619 construction uses the NStar Expr rooted property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise622.lean#L109-L110
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise622.lean#L109-L110

import Definitions.hex_fd.hex_e3.Def_Scott1980_Neighborhood_Exercise621
import Definitions.hex_6f.hex_e2.Def_Scott1980_Neighborhood_Exercise622
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap Scott1980.Neighborhood.Exercise619
open Scott1980.Neighborhood.Example62 Scott1980.Neighborhood.ExampleB
open Scott1980.Neighborhood.Exercise619

theorem Scott1980.Neighborhood.Exercise619.NStarExpr_rooted {N : ScottSys} (hN : ([] : Str) ∈ N.sys.master) :
    (NStarExpr N).RootedConst := by sorry
