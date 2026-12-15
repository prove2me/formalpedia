-- Prove2me | Theorems.hex_61.hex_d6.Thm_LangtonsAnt_Big_wfind_sound
-- name    : LangtonsAnt.Big.wfind_sound
-- status  : Proved
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:29:56.516816+00:00
-- url     : https://prove2.me/theorems/61d60d38-af5f-51d8-94cd-899430256183
-- title:
--   Soundness of sparse highway search in the $1024 \times 1024$ byte window
-- statement:
--   Let $o : \mathrm{Cell}$ be a window corner. For every block budget $\mathrm{fuel} \in \mathbb{N}$, byte array $g : \mathrm{ByteArray}$, position $p : \mathrm{Cell}$, heading $d : \mathrm{Dir}$, diagonal bound $b : \mathrm{Bound}$, prior drift $\mathrm{prev} : \mathrm{Option}\;\mathrm{Drift}$, and streak count $\mathrm{streak} \in \mathbb{N}$, if $\mathrm{Big.wfind}\;o\;\mathrm{fuel}\;g\;p\;d\;b\;\mathrm{prev}\;\mathrm{streak} = \mathrm{true}$ and $\mathrm{Bnd}\;b\;(\mathrm{Big.wabs}\;o\;g\;p\;d)$ holds, then
--
--   $$\exists (w : \mathrm{Drift})\;(D : \mathbb{N})\;(R : \mathrm{Cell} \to \mathrm{Prop}),\; \mathrm{HighwayCert}\;P\;w.\mathrm{vec}\;R\;(\mathrm{run}\;(P \cdot D)\;(\mathrm{Big.wabs}\;o\;g\;p\;d)).$$
--
--   This certifies the enlarged $1024 \times 1024$ highway searcher for wide three-black-cell excursions behind far first cells.
--
--   **Formalization Note.** Formalized in `LangtonsAnt.FastBig` (lines 428–487).
-- source:
--   Zukai Wang (2026), "Langton's Ant – The Highway Conjecture for Three Black Cells", https://zukskywalker.github.io/PhysAI-Zen/2026/12/10/langtons-ant/ (archive: https://github.com/ZukSkyWalker/PhysAI-Zen/blob/f0b2aca/docs/downloads/langtons-ant-2026-12-14.zip), proofs/langtons_ant/lean/LangtonsAnt/FastBig.lean#L428-L487

import Definitions.hex_ff.hex_53.Def_LangtonsAnt_FastBig
open LangtonsAnt LangtonsAnt.Big

theorem LangtonsAnt.Big.wfind_sound (o : Cell) : ∀ (fuel : Nat) (g : ByteArray) (p : Cell) (d : Dir) (b : Bound)
    (prev : Option Drift) (streak : Nat), wfind o fuel g p d b prev streak = true → Bnd b (wabs o g p d) →
    ∃ (w : Drift) (D : Nat) (R : Cell → Prop), HighwayCert P w.vec R (run (P * D) (wabs o g p d)) := by sorry
