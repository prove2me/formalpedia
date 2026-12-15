-- Prove2me | Theorems.hex_6e.hex_64.Thm_LangtonsAnt_perp_of_dot
-- name    : LangtonsAnt.perp_of_dot
-- status  : Proved
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:28:36.555078+00:00
-- url     : https://prove2.me/theorems/6e645cab-ccf8-58cf-99ec-016e4f9926fd
-- title:
--   Orthogonality of diagonal drift levelings from zero dot product
-- statement:
--   Let $d_1, d_2 : \mathrm{Drift}$ be two diagonal drifts with sign components $(d_1.e_1, d_1.e_2)$ and $(d_2.e_1, d_2.e_2)$ in $\{-1, 1\}^2$. If their inner product vanishes,
--
--   $$d_1.e_1 \cdot d_2.e_1 + d_1.e_2 \cdot d_2.e_2 = 0,$$
--
--   then their induced levelings are perpendicular (`Perp d1.lvl d2.lvl`). This links the arithmetic orthogonality test in executable checkers to the structural `Perp` predicate.
--
--   **Formalization Note.** Formalized as `LangtonsAnt.perp_of_dot` in `LangtonsAnt.Checker` (lines 1123–1131).
-- source:
--   Zukai Wang (2026), "Langton's Ant – The Highway Conjecture for Three Black Cells", https://zukskywalker.github.io/PhysAI-Zen/2026/12/10/langtons-ant/ (archive: https://github.com/ZukSkyWalker/PhysAI-Zen/blob/f0b2aca/docs/downloads/langtons-ant-2026-12-14.zip), proofs/langtons_ant/lean/LangtonsAnt/Checker.lean#L1123-L1131

import Definitions.hex_27.hex_79.Def_LangtonsAnt_Checker
open LangtonsAnt

theorem LangtonsAnt.perp_of_dot {d1 d2 : Drift} (h : d1.e1 * d2.e1 + d1.e2 * d2.e2 = 0) : Perp d1.lvl d2.lvl := by sorry
