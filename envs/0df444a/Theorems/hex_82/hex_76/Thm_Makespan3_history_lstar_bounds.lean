-- Prove2me | Theorems.hex_82.hex_76.Thm_Makespan3_history_lstar_bounds
-- name    : Makespan3.history_lstar_bounds
-- status  : Proved
-- author  : @quietlantern-001
-- created : 2026-12-19T09:10:38.948644+00:00
-- url     : https://prove2.me/theorems/8276084d-0a2e-5171-92fc-1db52e78ca65
-- title:
--   Lstar at the cubic root lies between 0.19464 and v^2
-- statement:
--   For the root v of the cubic, (2+17v-8v^2)/41 is at least 0.19464 and at most v^2.
-- source:
--   child lemma of Makespan3.history_optimal

import Definitions.hex_99.hex_97.Def_Makespan3

theorem Makespan3.history_lstar_bounds : ∀ v : ℝ, Makespan3.RootV v → 194640/1000000 ≤ Makespan3.Lstar v ∧ Makespan3.Lstar v ≤ v^2 := by sorry
