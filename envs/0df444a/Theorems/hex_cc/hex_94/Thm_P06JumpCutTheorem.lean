-- Prove2me | Theorems.hex_cc.hex_94.Thm_P06JumpCutTheorem
-- name    : P06JumpCutTheorem
-- status  : Proved
-- author  : @hao jia
-- created : 2026-12-12T19:32:37.998658+00:00
-- url     : https://prove2.me/theorems/cc94c4ba-2b3f-5891-9eb3-720553c1dd41
-- title:
--   Exact positions and minimum jump-incidence budget for minimal cuts of size at least four
-- statement:
--   Let $k=|I|+2\ge4$ vertices be strictly internal to a directed successor chain. They can form an inclusion-minimal vertex separator after adding jumps of length two or three if and only if the two outer gaps are in $\{2,3\}$ and all other gaps are three. Among all such realizations, exactly $2k-4$ violations are necessary and sufficient. There is no restriction on additional space before the first or after the last cut vertex.
-- source:
--   P06 jump-three separator study, 12 December 2026, corrected geometry and optimal budget for k at least four.

import Definitions.hex_52.hex_36.Def_P06JumpCut

theorem P06JumpCutTheorem : ∀ B : P06JumpCut.Board, B.Statement := by sorry
