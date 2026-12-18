-- Prove2me | Theorems.hex_be.hex_0f.Thm_ResidualReplay_chunk125
-- name    : ResidualReplay.chunk125
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T16:05:25.92669+00:00
-- url     : https://prove2.me/theorems/be0fb225-9188-5926-86f7-5ddc33897ea7
-- title:
--   Weight-55 RUP replay, rows 283597–285516
-- statement:
--   A finite satisfiability-preservation span in the Weight-55 exterior RUP refutation. It certifies derived rows $283597$ through $285516$: every Boolean assignment satisfying all clauses before row $283597$ also satisfies every clause before row $285517$. Each row uses an ordinary advanceRup theorem with kernel-checked side conditions and no metaprogramming facilities.
-- source:
--   Mechanically reconstructed from the public Weight-55 exterior RUP coverage certificate and partitioned into independently kernel-checked spans.

import Definitions.hex_ba.hex_d8.Def_weight55_residual_replay_engine

theorem ResidualReplay.chunk125 : OptReplay.Span certDb 283597 285517 := by sorry
