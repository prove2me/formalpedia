-- Prove2me | Theorems.hex_5e.hex_74.Thm_LangtonsAnt_fastNear_sound
-- name    : LangtonsAnt.fastNear_sound
-- status  : Proved
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:29:55.693046+00:00
-- url     : https://prove2.me/theorems/5e74731a-914b-5891-9e2d-b699a0b444fd
-- title:
--   Depth-$0$ soundness of the $512 \times 512$ windowed near-contact walker
-- statement:
--   For every black-cell list $\zeta : \mathrm{List}\;\mathrm{Cell}$, the $512 \times 512$ windowed near-contact walker $\mathrm{fastNear}\;\zeta$ satisfies
--
--   $$\mathrm{NearSound}\;0\;\zeta\;(\mathrm{fastNear}\;\zeta),$$
--
--   meaning that whenever $\mathrm{fastNear}\;\zeta\;n\;c\;\mathrm{seen} = \mathrm{true}$ from $c.\mathrm{abs} = \mathrm{run}\;t\;(\mathrm{ofCells}\;\zeta)$ with a valid pre-$t$ visited set $\mathrm{seen}$, every cell first visited at any $t' \in [t, t + n)$ yields a configuration closed to depth $0$ from $t' + 1$ onward.
--
--   This accelerates depth-$1$ state closure (`S1`, `S1W`) by probing near third cells in a $512 \times 512$ byte window before falling back to hash-set search.
--
--   **Formalization Note.** Formalized in `LangtonsAnt.Fast` (lines 922–924).
-- source:
--   Zukai Wang (2026), "Langton's Ant – The Highway Conjecture for Three Black Cells", https://zukskywalker.github.io/PhysAI-Zen/2026/12/10/langtons-ant/ (archive: https://github.com/ZukSkyWalker/PhysAI-Zen/blob/f0b2aca/docs/downloads/langtons-ant-2026-12-14.zip), proofs/langtons_ant/lean/LangtonsAnt/Fast.lean#L922-L924

import Definitions.hex_23.hex_36.Def_LangtonsAnt_Fast
open LangtonsAnt

theorem LangtonsAnt.fastNear_sound (ζ : List Cell) : NearSound 0 ζ (fastNear ζ) := by sorry
