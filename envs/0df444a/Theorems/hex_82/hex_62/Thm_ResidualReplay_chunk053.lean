-- Prove2me | Theorems.hex_82.hex_62.Thm_ResidualReplay_chunk053
-- name    : ResidualReplay.chunk053
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T15:31:06.328436+00:00
-- url     : https://prove2.me/theorems/8262ab11-8d05-561b-9d86-ac26b55756df
-- title:
--   Weight-55 RUP replay, rows 138317–140236
-- statement:
--   A finite satisfiability-preservation span in the Weight-55 exterior RUP refutation. It certifies derived rows $138317$ through $140236$: every Boolean assignment satisfying all clauses before row $138317$ also satisfies every clause before row $140237$. Each row uses an ordinary advanceRup theorem with kernel-checked side conditions and no metaprogramming facilities.
-- source:
--   Mechanically reconstructed from the public Weight-55 exterior RUP coverage certificate and partitioned into independently kernel-checked spans.

import Definitions.hex_ba.hex_d8.Def_weight55_residual_replay_engine

theorem ResidualReplay.chunk053 : OptReplay.Span certDb 138317 140237 := by sorry
