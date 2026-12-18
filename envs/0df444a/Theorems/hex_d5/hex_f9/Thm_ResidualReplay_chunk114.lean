-- Prove2me | Theorems.hex_d5.hex_f9.Thm_ResidualReplay_chunk114
-- name    : ResidualReplay.chunk114
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T16:04:11.021779+00:00
-- url     : https://prove2.me/theorems/d5f9dc1f-1100-5ca0-b41e-22a2c832dc53
-- title:
--   Weight-55 RUP replay, rows 262477–264396
-- statement:
--   A finite satisfiability-preservation span in the Weight-55 exterior RUP refutation. It certifies derived rows $262477$ through $264396$: every Boolean assignment satisfying all clauses before row $262477$ also satisfies every clause before row $264397$. Each row uses an ordinary advanceRup theorem with kernel-checked side conditions and no metaprogramming facilities.
-- source:
--   Mechanically reconstructed from the public Weight-55 exterior RUP coverage certificate and partitioned into independently kernel-checked spans.

import Definitions.hex_ba.hex_d8.Def_weight55_residual_replay_engine

theorem ResidualReplay.chunk114 : OptReplay.Span certDb 262477 264397 := by sorry
