-- Prove2me | Theorems.hex_7b.hex_aa.Thm_ResidualReplay_chunk073
-- name    : ResidualReplay.chunk073
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T15:42:22.255413+00:00
-- url     : https://prove2.me/theorems/7baa7106-3b55-53c2-b17a-3dde9cf93400
-- title:
--   Weight-55 RUP replay, rows 176397–178316
-- statement:
--   A finite satisfiability-preservation span in the Weight-55 exterior RUP refutation. It certifies derived rows $176397$ through $178316$: every Boolean assignment satisfying all clauses before row $176397$ also satisfies every clause before row $178317$. Each row uses an ordinary advanceRup theorem with kernel-checked side conditions and no metaprogramming facilities.
-- source:
--   Mechanically reconstructed from the public Weight-55 exterior RUP coverage certificate and partitioned into independently kernel-checked spans.

import Definitions.hex_ba.hex_d8.Def_weight55_residual_replay_engine

theorem ResidualReplay.chunk073 : OptReplay.Span certDb 176397 178317 := by sorry
