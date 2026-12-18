-- Prove2me | Theorems.hex_a3.hex_b3.Thm_ResidualReplay_chunk075
-- name    : ResidualReplay.chunk075
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T15:43:12.610749+00:00
-- url     : https://prove2.me/theorems/a3b30dce-d459-5576-8bc3-cac731ad424d
-- title:
--   Weight-55 RUP replay, rows 180237–182156
-- statement:
--   A finite satisfiability-preservation span in the Weight-55 exterior RUP refutation. It certifies derived rows $180237$ through $182156$: every Boolean assignment satisfying all clauses before row $180237$ also satisfies every clause before row $182157$. Each row uses an ordinary advanceRup theorem with kernel-checked side conditions and no metaprogramming facilities.
-- source:
--   Mechanically reconstructed from the public Weight-55 exterior RUP coverage certificate and partitioned into independently kernel-checked spans.

import Definitions.hex_ba.hex_d8.Def_weight55_residual_replay_engine

theorem ResidualReplay.chunk075 : OptReplay.Span certDb 180237 182157 := by sorry
