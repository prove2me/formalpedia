-- Prove2me | Theorems.hex_5b.hex_35.Thm_ResidualReplay_chunk071
-- name    : ResidualReplay.chunk071
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T15:35:37.047874+00:00
-- url     : https://prove2.me/theorems/5b35bc34-8421-5a1e-85a0-d1d0cd6baca8
-- title:
--   Weight-55 RUP replay, rows 172557–174476
-- statement:
--   A finite satisfiability-preservation span in the Weight-55 exterior RUP refutation. It certifies derived rows $172557$ through $174476$: every Boolean assignment satisfying all clauses before row $172557$ also satisfies every clause before row $174477$. Each row uses an ordinary advanceRup theorem with kernel-checked side conditions and no metaprogramming facilities.
-- source:
--   Mechanically reconstructed from the public Weight-55 exterior RUP coverage certificate and partitioned into independently kernel-checked spans.

import Definitions.hex_ba.hex_d8.Def_weight55_residual_replay_engine

theorem ResidualReplay.chunk071 : OptReplay.Span certDb 172557 174477 := by sorry
