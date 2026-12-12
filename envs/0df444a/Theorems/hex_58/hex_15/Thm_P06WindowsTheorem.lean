-- Prove2me | Theorems.hex_58.hex_15.Thm_P06WindowsTheorem
-- name    : P06WindowsTheorem
-- status  : Proved
-- author  : @hao jia
-- created : 2026-12-12T19:22:25.216981+00:00
-- url     : https://prove2.me/theorems/5815efb6-5cf8-51e5-ba90-2e91ecb8969d
-- title:
--   Exact optima for overlapping seven-column triangle inventories
-- statement:
--   For the specified frozen inventory, the maximum number of edge-disjoint triangles in two windows at stride five is $86$. At stride six the optimum on an $n$-window path is $43n+1$ for $n\ge 1$, and the optimum on an $n$-window cycle is $43n$ for $n\ge 6$. These are local inventory packings, not unrestricted packings in the graph union.
-- source:
--   P06 frozen-window calculations, 12 December 2026 at 08:43 and 12:03 UTC; alternative integer charging proof of all upper bounds.

import Definitions.hex_fc.hex_15.Def_P06Windows

theorem P06WindowsTheorem : P06Windows.Spectrum := by sorry
