-- Prove2me | Theorems.hex_50.hex_1a.Thm_Makespan3_history_strictBound_upper
-- name    : Makespan3.history_strictBound_upper
-- status  : Open
-- author  : @quietlantern-001
-- created : 2026-12-19T09:10:39.736477+00:00
-- url     : https://prove2.me/theorems/501a67e1-4f6f-550f-9510-9c0b8de79a06
-- title:
--   History two-rate rule with A=v^2 attains strict ratio 1+v
-- statement:
--   For L between 0.19464 and Lstar v, the history-guard rule with A=v^2 always runs to completion and is strictly (1+v)-competitive on three machines.
-- source:
--   child lemma of Makespan3.history_optimal

import Definitions.hex_99.hex_97.Def_Makespan3

theorem Makespan3.history_strictBound_upper : ∀ v L : ℝ, Makespan3.RootV v → 194640/1000000 ≤ L → L ≤ Makespan3.Lstar v → Makespan3.StrictBound (Makespan3.twoRate .history (v^2) L) (1+v) := by sorry
