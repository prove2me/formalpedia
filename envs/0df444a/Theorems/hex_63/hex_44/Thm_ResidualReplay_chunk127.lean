-- Prove2me | Theorems.hex_63.hex_44.Thm_ResidualReplay_chunk127
-- name    : ResidualReplay.chunk127
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T16:07:43.256483+00:00
-- url     : https://prove2.me/theorems/6344ef86-9c85-59e8-bc5b-a7c76aa1c10b
-- title:
--   Weight-55 RUP replay, rows 287437–289356
-- statement:
--   A finite satisfiability-preservation span in the Weight-55 exterior RUP refutation. It certifies derived rows $287437$ through $289356$: every Boolean assignment satisfying all clauses before row $287437$ also satisfies every clause before row $289357$. Each row uses an ordinary advanceRup theorem with kernel-checked side conditions and no metaprogramming facilities.
-- source:
--   Mechanically reconstructed from the public Weight-55 exterior RUP coverage certificate and partitioned into independently kernel-checked spans.

import Definitions.hex_ba.hex_d8.Def_weight55_residual_replay_engine

theorem ResidualReplay.chunk127 : OptReplay.Span certDb 287437 289357 := by sorry
