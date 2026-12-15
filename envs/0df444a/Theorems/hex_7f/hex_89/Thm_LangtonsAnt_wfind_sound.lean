-- Prove2me | Theorems.hex_7f.hex_89.Thm_LangtonsAnt_wfind_sound
-- name    : LangtonsAnt.wfind_sound
-- status  : Proved
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:29:40.952902+00:00
-- url     : https://prove2.me/theorems/7f893627-8adc-5f07-a9f8-101a5a1f32a6
-- title:
--   Soundness of sparse highway search in the $512 \times 512$ byte window
-- statement:
--   Let $o : \mathrm{Cell}$ be a window corner. For every block budget $\mathrm{fuel} \in \mathbb{N}$, byte array $g : \mathrm{ByteArray}$, position $p : \mathrm{Cell}$, heading $d : \mathrm{Dir}$, diagonal bound $b : \mathrm{Bound}$, candidate drift $\mathrm{prev} : \mathrm{Option}\;\mathrm{Drift}$, and streak length $\mathrm{streak} \in \mathbb{N}$, if $\mathrm{wfind}\;o\;\mathrm{fuel}\;g\;p\;d\;b\;\mathrm{prev}\;\mathrm{streak} = \mathrm{true}$ and $\mathrm{Bnd}\;b\;(\mathrm{wabs}\;o\;g\;p\;d)$ holds, then a highway certificate is reached after some number of $P$-step blocks:
--
--   $$\exists (w : \mathrm{Drift})\;(D : \mathbb{N})\;(R : \mathrm{Cell} \to \mathrm{Prop}),\; \mathrm{HighwayCert}\;P\;w.\mathrm{vec}\;R\;(\mathrm{run}\;(P \cdot D)\;(\mathrm{wabs}\;o\;g\;p\;d)).$$
--
--   This certifies the fast $512 \times 512$ byte-array highway searcher used for single states and near-contact probes.
--
--   **Formalization Note.** Formalized in `LangtonsAnt.Fast` (lines 550–609).
-- source:
--   Zukai Wang (2026), "Langton's Ant – The Highway Conjecture for Three Black Cells", https://zukskywalker.github.io/PhysAI-Zen/2026/12/10/langtons-ant/ (archive: https://github.com/ZukSkyWalker/PhysAI-Zen/blob/f0b2aca/docs/downloads/langtons-ant-2026-12-14.zip), proofs/langtons_ant/lean/LangtonsAnt/Fast.lean#L550-L609

import Definitions.hex_23.hex_36.Def_LangtonsAnt_Fast
open LangtonsAnt

theorem LangtonsAnt.wfind_sound (o : Cell) : ∀ (fuel : Nat) (g : ByteArray) (p : Cell) (d : Dir) (b : Bound)
    (prev : Option Drift) (streak : Nat), wfind o fuel g p d b prev streak = true → Bnd b (wabs o g p d) →
    ∃ (w : Drift) (D : Nat) (R : Cell → Prop), HighwayCert P w.vec R (run (P * D) (wabs o g p d)) := by sorry
