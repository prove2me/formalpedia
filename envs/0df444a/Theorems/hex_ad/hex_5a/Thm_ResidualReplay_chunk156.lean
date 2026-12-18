-- Prove2me | Theorems.hex_ad.hex_5a.Thm_ResidualReplay_chunk156
-- name    : ResidualReplay.chunk156
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T16:21:39.652238+00:00
-- url     : https://prove2.me/theorems/ad5abacb-638e-52f5-8731-5a64ca8e293d
-- title:
--   Weight-55 RUP replay, rows 338637–341516
-- statement:
--   A finite satisfiability-preservation span in the Weight-55 exterior RUP refutation. It certifies derived rows $338637$ through $341516$: every Boolean assignment satisfying all clauses before row $338637$ also satisfies every clause before row $341517$. Each row uses an ordinary advanceRup theorem with kernel-checked side conditions and no metaprogramming facilities.
-- source:
--   Mechanically reconstructed from the public Weight-55 exterior RUP coverage certificate and partitioned into independently kernel-checked spans.

import Definitions.hex_ba.hex_d8.Def_weight55_residual_replay_engine

theorem ResidualReplay.chunk156 : OptReplay.Span certDb 338637 341517 := by sorry
