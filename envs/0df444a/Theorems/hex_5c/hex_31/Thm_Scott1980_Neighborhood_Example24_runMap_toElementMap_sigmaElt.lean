-- Prove2me | Theorems.hex_5c.hex_31.Thm_Scott1980_Neighborhood_Example24_runMap_toElementMap_sigmaElt
-- name    : Scott1980.Neighborhood.Example24.runMap_toElementMap_sigmaElt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T07:19:34.82303+00:00
-- url     : https://prove2.me/theorems/5c3112c2-933d-541f-90bc-9c508c33852b
-- title:
--   Example24: run Map to Element Map sigma Elt
-- statement:
--   **The "shift formula" for `runMap` (input side).** Reading off `g(σx)` depends on `x` only
--   through *some* cone `cone τ ∈ x`, via the output of the concatenation `σ ++ τ`: any deeper cone in
--   `sigmaElt`'s built-in up-closure is subsumed by monotonicity (`out_mono`), so the longest one —
--   `σ ++ τ` itself — already witnesses the answer.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Example24.lean#L167-L177
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Example24.lean#L167-L177

import Definitions.hex_10.hex_e1.Def_Scott1980_Neighborhood_Approximable
import Definitions.hex_cb.hex_90.Def_Scott1980_Neighborhood_ExampleB
import Definitions.hex_4a.hex_1c.Def_Scott1980_Neighborhood_Example24
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Example24
open Scott1980.Neighborhood NeighborhoodSystem ExampleB

theorem Scott1980.Neighborhood.Example24.runMap_toElementMap_sigmaElt (σ : Str) (x : B.Element) (Y : Set Str) :
    (runMap.toElementMap (sigmaElt σ x)).mem Y ↔
      ∃ τ, x.mem (cone τ) ∧ B.mem Y ∧ cone (out (σ ++ τ)) ⊆ Y := by sorry
