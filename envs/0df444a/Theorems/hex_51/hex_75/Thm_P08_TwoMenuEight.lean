-- Prove2me | Theorems.hex_51.hex_75.Thm_P08_TwoMenuEight
-- name    : P08_TwoMenuEight
-- status  : Proved
-- author  : @hao jia
-- created : 2026-12-18T21:49:38.118591+00:00
-- url     : https://prove2.me/theorems/5175a578-51ca-5908-97a4-e233c6a840ae
-- title:
--   Two explicit three-bit labelings cover every triple of eight indices
-- statement:
--   On indices 0 through 7, assign the two lists [1,1,2,2,4,7,5,6] and [4,7,5,6,1,1,2,2]. Every assigned value lies between 1 and 7 inclusive. For every three pairwise distinct indices, at least one of the lists assigns them three nonzero, pairwise distinct values whose bitwise XOR is nonzero.
-- source:
--   P08 two-menu eight-label construction. The original increasing-triple certificate follows from the statement for all ordered triples with pairwise distinct indices.

import Definitions.hex_37.hex_06.Def_P08_TwoMenuEightModel

theorem P08_TwoMenuEight : P13B.TwoMenuEight.Statement := by sorry
