-- Prove2me | Theorems.hex_d5.hex_6c.Thm_LangtonsAnt_Big_wrunL_sound
-- name    : LangtonsAnt.Big.wrunL_sound
-- status  : Proved
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:29:56.471579+00:00
-- url     : https://prove2.me/theorems/d56c02b2-5371-51db-9529-7e9fc1a4e053
-- title:
--   Soundness of $n$-step traced execution in the $1024 \times 1024$ byte window
-- statement:
--   Let $o : \mathrm{Cell}$ be a window corner. For every $n \in \mathbb{N}$, byte array $g : \mathrm{ByteArray}$, coordinates $x, y \in \mathbb{Z}$, heading $d : \mathrm{Dir}$, and outputs $((g', p', d'), ps)$ with $\mathrm{Big.wrunL}\;o\;n\;g\;x\;y\;d = \mathrm{some}\;((g', p', d'), ps)$,
--
--   $$\mathrm{Big.wabs}\;o\;g'\;p'\;d' = \mathrm{run}\;n\;(\mathrm{Big.wabs}\;o\;g\;\langle x, y \rangle\;d) \;\land\; ps = \mathrm{posList}\;n\;(\mathrm{Big.wabs}\;o\;g\;\langle x, y \rangle\;d).$$
--
--   This certifies traced $n$-step execution inside the $1024 \times 1024$ window for highway-certificate testing blocks.
--
--   **Formalization Note.** Formalized in `LangtonsAnt.FastBig` (lines 269–332).
-- source:
--   Zukai Wang (2026), "Langton's Ant – The Highway Conjecture for Three Black Cells", https://zukskywalker.github.io/PhysAI-Zen/2026/12/10/langtons-ant/ (archive: https://github.com/ZukSkyWalker/PhysAI-Zen/blob/f0b2aca/docs/downloads/langtons-ant-2026-12-14.zip), proofs/langtons_ant/lean/LangtonsAnt/FastBig.lean#L269-L332

import Definitions.hex_ff.hex_53.Def_LangtonsAnt_FastBig
open LangtonsAnt LangtonsAnt.Big

theorem LangtonsAnt.Big.wrunL_sound (o : Cell) : ∀ (n : Nat) (g : ByteArray) (x y : Int) (d : Dir) (g' : ByteArray) (p' : Cell)
    (d' : Dir) (ps : List Cell), wrunL o n g x y d = some ((g', p', d'), ps) →
      wabs o g' p' d' = run n (wabs o g ⟨x, y⟩ d) ∧ ps = posList n (wabs o g ⟨x, y⟩ d) := by sorry
