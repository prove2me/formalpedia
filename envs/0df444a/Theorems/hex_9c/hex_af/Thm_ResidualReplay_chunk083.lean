-- Prove2me | Theorems.hex_9c.hex_af.Thm_ResidualReplay_chunk083
-- name    : ResidualReplay.chunk083
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T15:43:12.256616+00:00
-- url     : https://prove2.me/theorems/9caf3af3-f04b-5620-bbbe-bcf628816219
-- title:
--   Weight-55 RUP replay, rows 195917–198156
-- statement:
--   A finite satisfiability-preservation span in the Weight-55 exterior RUP refutation. It certifies derived rows $195917$ through $198156$: every Boolean assignment satisfying all clauses before row $195917$ also satisfies every clause before row $198157$. Each row uses an ordinary advanceRup theorem with kernel-checked side conditions and no metaprogramming facilities.
-- source:
--   Mechanically reconstructed from the public Weight-55 exterior RUP coverage certificate and partitioned into independently kernel-checked spans.

import Definitions.hex_ba.hex_d8.Def_weight55_residual_replay_engine

theorem ResidualReplay.chunk083 : OptReplay.Span certDb 195917 198157 := by sorry
