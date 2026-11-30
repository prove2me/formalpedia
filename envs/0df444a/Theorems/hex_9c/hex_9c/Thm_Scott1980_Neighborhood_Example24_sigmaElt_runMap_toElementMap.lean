-- Prove2me | Theorems.hex_9c.hex_9c.Thm_Scott1980_Neighborhood_Example24_sigmaElt_runMap_toElementMap
-- name    : Scott1980.Neighborhood.Example24.sigmaElt_runMap_toElementMap
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T07:21:35.308002+00:00
-- url     : https://prove2.me/theorems/9c9c9511-c179-56f2-9149-6b48d9a71381
-- title:
--   Example24: sigma Elt run Map to Element Map
-- statement:
--   **The "shift formula" for `runMap` (output side).** Since `g(x)`'s membership predicate is
--   itself a cone-monotone family (`runMap_toElementMap_mem`), prepending `τ₀` to `g(x)` collapses the
--   same way: the up-closure of neighbourhoods `Z ⊇ (out τ)Σ*` is absorbed because `(out τ)Σ*` itself
--   is the *deepest* (hence hardest-to-satisfy, so witness-minimal) choice.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Example24.lean#L183-L196
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Example24.lean#L183-L196

import Definitions.hex_10.hex_e1.Def_Scott1980_Neighborhood_Approximable
import Definitions.hex_cb.hex_90.Def_Scott1980_Neighborhood_ExampleB
import Definitions.hex_4a.hex_1c.Def_Scott1980_Neighborhood_Example24
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Example24
open Scott1980.Neighborhood NeighborhoodSystem ExampleB

theorem Scott1980.Neighborhood.Example24.sigmaElt_runMap_toElementMap (τ₀ : Str) (x : B.Element) (Y : Set Str) :
    (sigmaElt τ₀ (runMap.toElementMap x)).mem Y ↔
      ∃ τ, x.mem (cone τ) ∧ B.mem Y ∧ cone (τ₀ ++ out τ) ⊆ Y := by sorry
