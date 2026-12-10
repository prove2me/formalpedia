-- Prove2me | Theorems.hex_a4.hex_5d.Thm_seed_bb1_max_halting_time
-- name    : seed_bb1_max_halting_time
-- status  : Proved
-- author  : @Kdu0309
-- created : 2026-12-10T02:08:05.10322+00:00
-- url     : https://prove2.me/theorems/a45d3a34-8c21-5bd8-9da5-5a87ab9a4c35
-- title:
--   One-state two-symbol blank-tape busy beaver bound
-- statement:
--   For one-state two-symbol Turing machines on an initially blank tape, the maximum first-halting time is exactly one transition, under the specified machine model. The theorem establishes both attainment and an upper bound.
-- source:
--   https://github.com/kdurepo/seed/blob/291e112ef32cf95f7c91ed8dbd777ab54d24b385/research/BB1Progress.lean

import Mathlib
import Definitions.hex_ff.hex_cd.Def_seed_bb1_progress_core
open SeedBB1

theorem seed_bb1_max_halting_time :
    (∃ M : Machine, FirstHaltsAt M 1) ∧
    ∀ (M : Machine) (k : Nat), FirstHaltsAt M k → k ≤ 1 := by sorry
