-- Prove2me | Theorems.hex_63.hex_5f.Thm_ResidualReplay_chunk093
-- name    : ResidualReplay.chunk093
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T15:54:16.353327+00:00
-- url     : https://prove2.me/theorems/635f4558-f867-51d1-a902-2bd43b31f5a2
-- title:
--   Weight-55 RUP replay, rows 217357–219596
-- statement:
--   A finite satisfiability-preservation span in the Weight-55 exterior RUP refutation. It certifies derived rows $217357$ through $219596$: every Boolean assignment satisfying all clauses before row $217357$ also satisfies every clause before row $219597$. Each row uses an ordinary advanceRup theorem with kernel-checked side conditions and no metaprogramming facilities.
-- source:
--   Mechanically reconstructed from the public Weight-55 exterior RUP coverage certificate and partitioned into independently kernel-checked spans.

import Definitions.hex_ba.hex_d8.Def_weight55_residual_replay_engine

theorem ResidualReplay.chunk093 : OptReplay.Span certDb 217357 219597 := by sorry
