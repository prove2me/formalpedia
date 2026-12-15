-- Prove2me | Theorems.hex_d3.hex_7f.Thm_LangtonsAnt_findSparse_sound
-- name    : LangtonsAnt.findSparse_sound
-- status  : Proved
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:28:40.469321+00:00
-- url     : https://prove2.me/theorems/d37f0cf7-9054-5239-87f1-3f2dfa34c07f
-- title:
--   Soundness of the sparse-schedule single-state highway search
-- statement:
--   Let $\mathrm{fuel}, \mathrm{streak} \in \mathbb{N}$, $c : \mathrm{CSt}$, $\mathrm{prev} : \mathrm{Option}\;\mathrm{Drift}$, and $w : \mathrm{Drift}$. If `findSparse fuel c prev streak = some w` (testing the certificate only on power-of-two drift streaks), then there exist a block count $D \in \mathbb{N}$ and a region $R : \mathrm{Cell} \to \mathrm{Prop}$ such that `HighwayCert P w.vec R (run (P * D) c.abs)` holds.
--
--   This justifies the fast sparse-testing search used to settle individual states without external certificates.
--
--   **Formalization Note.** Formalized as `LangtonsAnt.findSparse_sound` in `LangtonsAnt.CoverFamilies` (lines 160–200).
-- source:
--   Zukai Wang (2026), "Langton's Ant – The Highway Conjecture for Three Black Cells", https://zukskywalker.github.io/PhysAI-Zen/2026/12/10/langtons-ant/ (archive: https://github.com/ZukSkyWalker/PhysAI-Zen/blob/f0b2aca/docs/downloads/langtons-ant-2026-12-14.zip), proofs/langtons_ant/lean/LangtonsAnt/CoverFamilies.lean#L160-L200

import Definitions.hex_be.hex_f1.Def_LangtonsAnt_CoverFamilies
open LangtonsAnt

theorem LangtonsAnt.findSparse_sound : ∀ (fuel : Nat) (c : CSt) (prev : Option Drift) (streak : Nat) (w : Drift),
    findSparse fuel c prev streak = some w → ∃ D R, HighwayCert P w.vec R (run (P * D) c.abs) := by sorry
