-- Prove2me | Theorems.hex_66.hex_3b.Thm_ResidualReplay_chunk084
-- name    : ResidualReplay.chunk084
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T15:43:10.917617+00:00
-- url     : https://prove2.me/theorems/663bb667-44a9-557b-8aa0-66af545d4301
-- title:
--   Weight-55 RUP replay, rows 198157–200396
-- statement:
--   A finite satisfiability-preservation span in the Weight-55 exterior RUP refutation. It certifies derived rows $198157$ through $200396$: every Boolean assignment satisfying all clauses before row $198157$ also satisfies every clause before row $200397$. Each row uses an ordinary advanceRup theorem with kernel-checked side conditions and no metaprogramming facilities.
-- source:
--   Mechanically reconstructed from the public Weight-55 exterior RUP coverage certificate and partitioned into independently kernel-checked spans.

import Definitions.hex_ba.hex_d8.Def_weight55_residual_replay_engine

theorem ResidualReplay.chunk084 : OptReplay.Span certDb 198157 200397 := by sorry
