-- Prove2me | Theorems.hex_8e.hex_13.Thm_LangtonsAnt_singleF_sound
-- name    : LangtonsAnt.singleF_sound
-- status  : Proved
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:29:24.361408+00:00
-- url     : https://prove2.me/theorems/8e13da67-daf7-5181-9276-4479a2476472
-- title:
--   Soundness of the fuel-bounded single-state highway search
-- statement:
--   Let $\mathrm{fuel} \in \mathbb{N}$ and $\mathrm{cells} : \mathrm{List}\; \mathrm{Cell}$ satisfy `singleF fuel cells = true` (meaning `findSparse fuel (initC cells) none 0` returns `some w` for some drift $w$). Then the initial state `ofCells cells` reaches a period-$104$ highway:
--
--   $$\mathrm{singleF}\; \mathrm{fuel}\; \mathrm{cells} = \mathrm{true} \implies \mathrm{Good}\; \mathrm{cells}.$$
--
--   This validates single-state (`tag = 0`) leaves inside parametric box-covering certificates.
--
--   **Formalization Note.** Formalized as `LangtonsAnt.singleF_sound` in module `LangtonsAnt.CoverBox` (lines 216–223).
-- source:
--   Zukai Wang (2026), "Langton's Ant – The Highway Conjecture for Three Black Cells", https://zukskywalker.github.io/PhysAI-Zen/2026/12/10/langtons-ant/ (archive: https://github.com/ZukSkyWalker/PhysAI-Zen/blob/f0b2aca/docs/downloads/langtons-ant-2026-12-14.zip), proofs/langtons_ant/lean/LangtonsAnt/CoverBox.lean#L216-L223

import Definitions.hex_4e.hex_0d.Def_LangtonsAnt_CoverBox
open LangtonsAnt

theorem LangtonsAnt.singleF_sound {fuel : Nat} {cells : List Cell} (h : singleF fuel cells = true) : Good cells := by sorry
