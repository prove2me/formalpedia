-- Prove2me | Theorems.hex_50.hex_c4.Thm_LangtonsAnt_noMeet_sound
-- name    : LangtonsAnt.noMeet_sound
-- status  : Proved
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:29:24.713536+00:00
-- url     : https://prove2.me/theorems/50c41f5b-18a5-53b3-9442-6b54e8c5cece
-- title:
--   Soundness of diagonal non-intersection test for parametric box cells
-- statement:
--   Let $c_1, c_2 : \mathrm{BCell}$ be two parametric box cells on $\mathbb{Z}^2$, each given by a base cell and a list of parameter shift vectors, and let $\nu : \mathbb{N} \to \mathbb{N}$ be any parameter assignment. If the Boolean non-intersection test satisfies $\mathrm{noMeet}\;c_1\;c_2 = \mathrm{true}$, then the evaluated cells are distinct:
--
--   $$\mathrm{bcellAt}\;\nu\;c_1 \ne \mathrm{bcellAt}\;\nu\;c_2.$$
--
--   This certifies that two parametric cells of a box never coincide across all natural parameter values, allowing leaf expansion to rule out earlier visits to a contact cell.
--
--   **Formalization Note.** Formalized in `LangtonsAnt.NoMeet` (lines 169–182).
-- source:
--   Zukai Wang (2026), "Langton's Ant – The Highway Conjecture for Three Black Cells", https://zukskywalker.github.io/PhysAI-Zen/2026/12/10/langtons-ant/ (archive: https://github.com/ZukSkyWalker/PhysAI-Zen/blob/f0b2aca/docs/downloads/langtons-ant-2026-12-14.zip), proofs/langtons_ant/lean/LangtonsAnt/NoMeet.lean#L169-L182

import Definitions.hex_6e.hex_e5.Def_LangtonsAnt_NoMeet
open LangtonsAnt

theorem LangtonsAnt.noMeet_sound {c₁ c₂ : BCell} (h : noMeet c₁ c₂ = true) (ν : Nat → Nat) :
    bcellAt ν c₁ ≠ bcellAt ν c₂ := by sorry
