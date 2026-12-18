-- Prove2me | Theorems.hex_67.hex_f4.Thm_ResidualReplay_chunk123
-- name    : ResidualReplay.chunk123
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T16:05:22.335496+00:00
-- url     : https://prove2.me/theorems/67f4656f-9b83-57fb-8d7e-ded32feaf648
-- title:
--   Weight-55 RUP replay, rows 279437–281676
-- statement:
--   A finite satisfiability-preservation span in the Weight-55 exterior RUP refutation. It certifies derived rows $279437$ through $281676$: every Boolean assignment satisfying all clauses before row $279437$ also satisfies every clause before row $281677$. Each row uses an ordinary advanceRup theorem with kernel-checked side conditions and no metaprogramming facilities.
-- source:
--   Mechanically reconstructed from the public Weight-55 exterior RUP coverage certificate and partitioned into independently kernel-checked spans.

import Definitions.hex_ba.hex_d8.Def_weight55_residual_replay_engine

theorem ResidualReplay.chunk123 : OptReplay.Span certDb 279437 281677 := by sorry
