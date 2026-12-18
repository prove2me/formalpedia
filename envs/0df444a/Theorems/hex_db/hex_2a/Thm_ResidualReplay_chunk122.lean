-- Prove2me | Theorems.hex_db.hex_2a.Thm_ResidualReplay_chunk122
-- name    : ResidualReplay.chunk122
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T16:06:06.800422+00:00
-- url     : https://prove2.me/theorems/db2a250f-c2e8-5910-a3c8-b5022a8d1952
-- title:
--   Weight-55 RUP replay, rows 277197–279436
-- statement:
--   A finite satisfiability-preservation span in the Weight-55 exterior RUP refutation. It certifies derived rows $277197$ through $279436$: every Boolean assignment satisfying all clauses before row $277197$ also satisfies every clause before row $279437$. Each row uses an ordinary advanceRup theorem with kernel-checked side conditions and no metaprogramming facilities.
-- source:
--   Mechanically reconstructed from the public Weight-55 exterior RUP coverage certificate and partitioned into independently kernel-checked spans.

import Definitions.hex_ba.hex_d8.Def_weight55_residual_replay_engine

theorem ResidualReplay.chunk122 : OptReplay.Span certDb 277197 279437 := by sorry
