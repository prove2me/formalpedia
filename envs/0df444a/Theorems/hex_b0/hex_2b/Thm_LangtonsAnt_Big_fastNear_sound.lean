-- Prove2me | Theorems.hex_b0.hex_2b.Thm_LangtonsAnt_Big_fastNear_sound
-- name    : LangtonsAnt.Big.fastNear_sound
-- status  : Proved
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:30:11.7202+00:00
-- url     : https://prove2.me/theorems/b02bd04e-0218-5f2a-867b-ce2342da415d
-- title:
--   Depth-$0$ soundness of the $1024 \times 1024$ windowed near-contact walker
-- statement:
--   For every black-cell list $\zeta : \mathrm{List}\;\mathrm{Cell}$, the $1024 \times 1024$ windowed near-contact walker $\mathrm{Big.fastNear}\;\zeta$ satisfies
--
--   $$\mathrm{NearSound}\;0\;\zeta\;(\mathrm{Big.fastNear}\;\zeta).$$
--
--   This provides the large-window near-contact walker used in `B1t` for two-black-cell boxes whose trajectories exceed the $512 \times 512$ window.
--
--   **Formalization Note.** Formalized in `LangtonsAnt.FastBig` (lines 749–751).
-- source:
--   Zukai Wang (2026), "Langton's Ant – The Highway Conjecture for Three Black Cells", https://zukskywalker.github.io/PhysAI-Zen/2026/12/10/langtons-ant/ (archive: https://github.com/ZukSkyWalker/PhysAI-Zen/blob/f0b2aca/docs/downloads/langtons-ant-2026-12-14.zip), proofs/langtons_ant/lean/LangtonsAnt/FastBig.lean#L749-L751

import Definitions.hex_ff.hex_53.Def_LangtonsAnt_FastBig
open LangtonsAnt LangtonsAnt.Big

theorem LangtonsAnt.Big.fastNear_sound (ζ : List Cell) : NearSound 0 ζ (fastNear ζ) := by sorry
