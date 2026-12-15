-- Prove2me | Theorems.hex_4d.hex_68.Thm_LangtonsAnt_lineBox_at
-- name    : LangtonsAnt.lineBox_at
-- status  : Proved
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:29:24.403211+00:00
-- url     : https://prove2.me/theorems/4d68ec48-45ff-5c5e-875f-b4cbb66fd475
-- title:
--   Exact equivalence between a line's box and its parametric family
-- statement:
--   Let $k \in \mathbb{N}$, $\mathrm{us} : \mathrm{List}\; \mathrm{Use}$, $\nu : \mathbb{N} \to \mathbb{N}$, $cs : \mathrm{List}\; \mathrm{Spec}$ with `usesOk k us cs = true`, and $\mathrm{cells} : \mathrm{List}\; \mathrm{Cell}$. Then evaluating the box `lineBox k us cs cells` at $\nu$ produces the exact displaced cell list of the line's family at parameter map `useNu us ν`:
--
--   $$\mathrm{boxAt}\; (\mathrm{lineBox}\; k\; \mathrm{us}\; cs\; \mathrm{cells})\; \nu = \mathrm{cells}.\mathrm{map}\; \bigl(\mathrm{moveBy}\; (\mathrm{useNu}\; \mathrm{us}\; \nu)\; cs\bigr).$$
--
--   This allows leaf checks in box-covering trees to compare a target box directly against a stack-checker line by syntactic box comparison.
--
--   **Formalization Note.** Formalized as `LangtonsAnt.lineBox_at` in module `LangtonsAnt.CoverBox` (lines 355–361).
-- source:
--   Zukai Wang (2026), "Langton's Ant – The Highway Conjecture for Three Black Cells", https://zukskywalker.github.io/PhysAI-Zen/2026/12/10/langtons-ant/ (archive: https://github.com/ZukSkyWalker/PhysAI-Zen/blob/f0b2aca/docs/downloads/langtons-ant-2026-12-14.zip), proofs/langtons_ant/lean/LangtonsAnt/CoverBox.lean#L355-L361

import Definitions.hex_4e.hex_0d.Def_LangtonsAnt_CoverBox
open LangtonsAnt

theorem LangtonsAnt.lineBox_at (k : Nat) (us : List Use) (ν : Nat → Nat) {cs : List Spec}
    (h : usesOk k us cs = true) (cells : List Cell) :
    boxAt (lineBox k us cs cells) ν = cells.map (moveBy (useNu us ν) cs) := by sorry
