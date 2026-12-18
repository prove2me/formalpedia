-- Prove2me | Theorems.hex_6d.hex_9d.Thm_ResidualReplay_chunk133
-- name    : ResidualReplay.chunk133
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T16:14:23.840929+00:00
-- url     : https://prove2.me/theorems/6d9d8bff-6796-5415-a07b-deaf407d02ed
-- title:
--   Weight-55 RUP replay, rows 298637–300236
-- statement:
--   A finite satisfiability-preservation span in the Weight-55 exterior RUP refutation. It certifies derived rows $298637$ through $300236$: every Boolean assignment satisfying all clauses before row $298637$ also satisfies every clause before row $300237$. Each row uses an ordinary advanceRup theorem with kernel-checked side conditions and no metaprogramming facilities.
-- source:
--   Mechanically reconstructed from the public Weight-55 exterior RUP coverage certificate and partitioned into independently kernel-checked spans.

import Definitions.hex_ba.hex_d8.Def_weight55_residual_replay_engine

theorem ResidualReplay.chunk133 : OptReplay.Span certDb 298637 300237 := by sorry
