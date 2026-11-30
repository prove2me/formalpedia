-- Prove2me | Theorems.hex_d9.hex_10.Thm_Scott1980_Neighborhood_Exercise516_tmOp_strBot
-- name    : Scott1980.Neighborhood.Exercise516.tmOp_strBot
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:15:46.848456+00:00
-- url     : https://prove2.me/theorems/d9109f27-059a-58f6-8f4f-9351541c87e7
-- title:
--   Exercise516: tm Op str Bot
-- statement:
--   The value of `Φ` on a partial element `σ⊥` is `(0 · weave σ)⊥`, the leading `0` prepended to the
--   interleaving of `(flip σ)⊥` and `(tail σ)⊥`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise516ThueMorse.lean#L88-L95
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise516ThueMorse.lean#L88-L95

import Definitions.hex_7e.hex_00.Def_Scott1980_Neighborhood_Exercise516
import Mathlib.Data.Nat.Bits
import Definitions.hex_43.hex_d1.Def_Scott1980_Neighborhood_Exercise516ThueMorse
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise516
open Scott1980.Neighborhood NeighborhoodSystem ApproximableMap ExampleB Example44 Exercise419

theorem Scott1980.Neighborhood.Exercise516.tmOp_strBot (σ : Str) :
    tmOp.toElementMap (strBot σ)
      = strBot (false :: (mergeVal (flip σ) false σ.tail false).1) := by sorry
