-- Prove2me | Theorems.hex_84.hex_53.Thm_Scott1980_Neighborhood_UX_zero
-- name    : Scott1980.Neighborhood.UX_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:06:25.829915+00:00
-- url     : https://prove2.me/theorems/84538000-030a-509f-a752-740f26dfacae
-- title:
--   Neighborhood: UX zero
-- statement:
--   `hX0`: index `0` presents `U`'s master neighbourhood. `decodeQPairList 0 = []`
--   (`decodeList_zero`), so `canonList` falls back to its `[(0,1)]` branch, which presents
--   `U.master` exactly as in `U_mem_presentedIntervals_canonList`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise812g1a.lean#L33-L39
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise812g1a.lean#L33-L39

import Definitions.hex_9a.hex_88.Def_Scott1980_Neighborhood_UComputablePresentation
import Definitions.hex_f4.hex_43.Def_Scott1980_Neighborhood_Exercise812g1a
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Domain.Recursive NeighborhoodSystem

theorem Scott1980.Neighborhood.UX_zero : UX 0 = U.master := by sorry
