-- Prove2me | Theorems.hex_c9.hex_07.Thm_Scott1980_Neighborhood_Example23_parityMap_toElementMap_sigmaElt
-- name    : Scott1980.Neighborhood.Example23.parityMap_toElementMap_sigmaElt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T07:14:58.003691+00:00
-- url     : https://prove2.me/theorems/c9075ed0-ad06-5791-b6c2-102fb24e57d9
-- title:
--   Example23: parity Map to Element Map sigma Elt
-- statement:
--   **The "shift formula" for `parityMap`.** Reading off the parity of `σx` depends on `x` only
--   through *some* cone `cone τ ∈ x`, via the scan of the concatenation `σ ++ τ`: any deeper cone in
--   `sigmaElt`'s built-in up-closure is subsumed by monotonicity (`valElt_scan_mono`), so the longest
--   one — `σ ++ τ` itself — already witnesses the answer. This is the key computation behind Exercise
--   2.16's second half: `parityMap` genuinely satisfies its own defining equations.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Example23.lean#L190-L199
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Example23.lean#L190-L199

import Definitions.hex_10.hex_e1.Def_Scott1980_Neighborhood_Approximable
import Definitions.hex_ee.hex_59.Def_Scott1980_Neighborhood_Example12
import Definitions.hex_cb.hex_90.Def_Scott1980_Neighborhood_ExampleB
import Definitions.hex_bb.hex_2d.Def_Scott1980_Neighborhood_Example23
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Example23
open Scott1980.Neighborhood NeighborhoodSystem ExampleB

theorem Scott1980.Neighborhood.Example23.parityMap_toElementMap_sigmaElt (σ : Str) (x : B.Element) (Y : Set Example12.Token) :
    (parityMap.toElementMap (sigmaElt σ x)).mem Y ↔
      ∃ τ, x.mem (cone τ) ∧ (valElt (scan (σ ++ τ))).mem Y := by sorry
