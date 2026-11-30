-- Prove2me | Theorems.hex_9c.hex_c4.Thm_ContiguousCake597_Approximate_HD_baseCol_L
-- name    : ContiguousCake597.Approximate.HD.baseCol_L
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T03:25:48.103983+00:00
-- url     : https://prove2.me/theorems/9cc478d6-a4bb-4724-9044-fc6bb833f55c
-- title:
--   Size of the base colouring
-- statement:
--   The base colouring of a line graph on $V$ vertices lives on the grid $[0,24V+5]\times[0,24V+5]\times[0,21]$.
-- source:
--   3D Sperner colouring of a line graph (Chen–Deng 2009 / DGP 2009 style tube embedding), referenced in DFHM arXiv:2209.15149 Remark 3; cited chain in Kawase–Roy–Sanpui STOC 2027 #597 §3

import Definitions.hex_6d.hex_71.Def_ContiguousCake597_Approximate_HDBase

namespace ContiguousCake597.Approximate.HD

theorem baseCol_L (G : LineGraph) :
    (baseCol G).L 0 = 24 * G.V + 5 ∧ (baseCol G).L 1 = 24 * G.V + 5 ∧ (baseCol G).L 2 = 21 := by sorry

end ContiguousCake597.Approximate.HD
