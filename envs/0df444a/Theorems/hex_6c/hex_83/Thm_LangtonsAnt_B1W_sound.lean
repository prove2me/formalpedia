-- Prove2me | Theorems.hex_6c.hex_83.Thm_LangtonsAnt_B1W_sound
-- name    : LangtonsAnt.B1W_sound
-- status  : Proved
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:29:56.124153+00:00
-- url     : https://prove2.me/theorems/6c838419-9e81-5b43-b65d-a98cc691901d
-- title:
--   Depth-$1$ soundness of the line-parameterized two-black-cell box verifier
-- statement:
--   Let $\mathrm{ok} : \mathrm{Line} \to \mathrm{Bool}$ satisfy $\mathrm{LineSound}\;\mathrm{ok}$ and let $\mathrm{oracle} : \mathrm{Box} \to \mathrm{List}\;\mathbb{Z}$. Then the parameterized two-black-cell box verifier $\mathrm{B1W}\;\mathrm{ok}\;\mathrm{oracle}$ satisfies
--
--   $$\mathrm{BoxSound}\;1\;(\mathrm{B1W}\;\mathrm{ok}\;\mathrm{oracle}).$$
--
--   This provides a unified depth-$1$ box soundness theorem covering `B1`, `B1q`, and `B1s`.
--
--   **Formalization Note.** Formalized in `LangtonsAnt.FastLines` (lines 229–234).
-- source:
--   Zukai Wang (2026), "Langton's Ant – The Highway Conjecture for Three Black Cells", https://zukskywalker.github.io/PhysAI-Zen/2026/12/10/langtons-ant/ (archive: https://github.com/ZukSkyWalker/PhysAI-Zen/blob/f0b2aca/docs/downloads/langtons-ant-2026-12-14.zip), proofs/langtons_ant/lean/LangtonsAnt/FastLines.lean#L229-L234

import Definitions.hex_a6.hex_b4.Def_LangtonsAnt_FastLines
open LangtonsAnt

theorem LangtonsAnt.B1W_sound {ok : Line → Bool} (hok : LineSound ok) (oracle : Box → List Int) :
    BoxSound 1 (B1W ok oracle) := by sorry
