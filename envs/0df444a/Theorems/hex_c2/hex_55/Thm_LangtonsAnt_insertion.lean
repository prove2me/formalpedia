-- Prove2me | Theorems.hex_c2.hex_55.Thm_LangtonsAnt_insertion
-- name    : LangtonsAnt.insertion
-- status  : Proved
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:27:50.649345+00:00
-- url     : https://prove2.me/theorems/c255e384-6eae-5798-abb9-2a4f677b3720
-- title:
--   Single-corridor Insertion Theorem for Langton's ant
-- statement:
--   Let $L$ be a diagonal leveling and $\tau$ a state carrying a guarded periodic highway corridor of period $P > 0$ across seam $s$. For every $n \in \mathbb{N}$, inserting $n$ additional periodic blocks of the corridor at seam $s$ (`stretchN L s n τ`) preserves the local dynamics on both sides of the seam, shifts all crossing times by exact linear multiples of $P$, and yields an infinite one-parameter family of trajectories controlled by a single finite reference run.
--
--   This theorem is the core analytic mechanism that collapses infinitely many placements of black cells along a highway corridor into finitely many checks.
-- source:
--   Zukai Wang (2026), "Langton's Ant – The Highway Conjecture for Three Black Cells", https://zukskywalker.github.io/PhysAI-Zen/2026/12/10/langtons-ant/ (archive: https://github.com/ZukSkyWalker/PhysAI-Zen/blob/f0b2aca/docs/downloads/langtons-ant-2026-12-14.zip), proofs/langtons_ant/lean/LangtonsAnt/Stretch.lean#L739-L784

import Definitions.hex_fe.hex_0b.Def_LangtonsAnt_Stretch
open LangtonsAnt

theorem LangtonsAnt.insertion {L : Leveling} {P : Nat} (hP : 0 < P) (n : Nat) {σ : State} {s : Int}
    {τ : State} {s' : Int} {m : Nat} (h : Guarded L P σ s τ s' m) :
    ∃ k, run k σ = τ ∧ run (k + P * n * m) (stretchN L s n σ) = stretchN L s' n τ := by sorry
