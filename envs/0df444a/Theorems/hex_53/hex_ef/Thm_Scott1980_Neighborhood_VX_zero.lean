-- Prove2me | Theorems.hex_53.hex_ef.Thm_Scott1980_Neighborhood_VX_zero
-- name    : Scott1980.Neighborhood.VX_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:37:22.803717+00:00
-- url     : https://prove2.me/theorems/53ef1dbb-5922-5ad9-82a6-c951a818a1c0
-- title:
--   Neighborhood: VX zero
-- statement:
--   `hY0`: index `0` presents `V`'s master neighbourhood. `Nat.unpair 0 = (0, 0)` and
--   `levelSet 0 0 = ∅`, so `canonIdx 0` falls back to `VmasterIdx = Nat.pair 0 1`
--   (`canonIdx_eq_master_of_empty`), whose `VX`-image is `V.master` (`VX_VmasterIdx`).
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise812g1b.lean#L37-L41
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise812g1b.lean#L37-L41

import Definitions.hex_c4.hex_58.Def_Scott1980_Neighborhood_LevelSetPrimrec
import Definitions.hex_e3.hex_8a.Def_Scott1980_Neighborhood_Exercise812g1b
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Domain.Recursive NeighborhoodSystem

theorem Scott1980.Neighborhood.VX_zero : VX 0 = V.master := by sorry
