-- Prove2me | Theorems.hex_65.hex_33.Thm_ResidualReplay_chunk117
-- name    : ResidualReplay.chunk117
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T16:02:09.655044+00:00
-- url     : https://prove2.me/theorems/65334e46-e419-5e9b-b12c-196d850aa671
-- title:
--   Weight-55 RUP replay, rows 268237–269836
-- statement:
--   A finite satisfiability-preservation span in the Weight-55 exterior RUP refutation. It certifies derived rows $268237$ through $269836$: every Boolean assignment satisfying all clauses before row $268237$ also satisfies every clause before row $269837$. Each row uses an ordinary advanceRup theorem with kernel-checked side conditions and no metaprogramming facilities.
-- source:
--   Mechanically reconstructed from the public Weight-55 exterior RUP coverage certificate and partitioned into independently kernel-checked spans.

import Definitions.hex_ba.hex_d8.Def_weight55_residual_replay_engine

theorem ResidualReplay.chunk117 : OptReplay.Span certDb 268237 269837 := by sorry
