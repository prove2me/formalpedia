-- Prove2me | Theorems.hex_82.hex_12.Thm_LangtonsAnt_findHighway_sound
-- name    : LangtonsAnt.findHighway_sound
-- status  : Proved
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:28:37.038377+00:00
-- url     : https://prove2.me/theorems/8212e040-532b-557d-95a5-4004b464a2b0
-- title:
--   Soundness of the block-by-block highway certificate search
-- statement:
--   Let $\mathrm{fuel}, B, F \in \mathbb{N}$, $c : \mathrm{CSt}$, $\mathrm{prev} : \mathrm{Option}\;\mathrm{Drift}$, and $w : \mathrm{Drift}$. If `findHighway fuel B c prev = some (F, w)`, then there exist a block offset $D \in \mathbb{N}$ with $F = B + D$ and a region $R : \mathrm{Cell} \to \mathrm{Prop}$ such that `HighwayCert P w.vec R (run (P * D) c.abs)` holds.
--
--   This certifies that the automated highway finder produces a genuine Highway Lemma certificate at the reported onset block $F$.
--
--   **Formalization Note.** Formalized as `LangtonsAnt.findHighway_sound` in `LangtonsAnt.CoverFamilies` (lines 77–108).
-- source:
--   Zukai Wang (2026), "Langton's Ant – The Highway Conjecture for Three Black Cells", https://zukskywalker.github.io/PhysAI-Zen/2026/12/10/langtons-ant/ (archive: https://github.com/ZukSkyWalker/PhysAI-Zen/blob/f0b2aca/docs/downloads/langtons-ant-2026-12-14.zip), proofs/langtons_ant/lean/LangtonsAnt/CoverFamilies.lean#L77-L108

import Definitions.hex_be.hex_f1.Def_LangtonsAnt_CoverFamilies
open LangtonsAnt

theorem LangtonsAnt.findHighway_sound : ∀ (fuel B : Nat) (c : CSt) (prev : Option Drift) (F : Nat) (w : Drift),
    findHighway fuel B c prev = some (F, w) →
    ∃ D, F = B + D ∧ ∃ R, HighwayCert P w.vec R (run (P * D) c.abs) := by sorry
