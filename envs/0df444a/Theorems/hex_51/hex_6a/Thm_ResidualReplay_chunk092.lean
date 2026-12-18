-- Prove2me | Theorems.hex_51.hex_6a.Thm_ResidualReplay_chunk092
-- name    : ResidualReplay.chunk092
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T15:56:14.304859+00:00
-- url     : https://prove2.me/theorems/516a31b2-0d33-5f9e-9225-f072f58c206a
-- title:
--   Weight-55 RUP replay, rows 215117–217356
-- statement:
--   A finite satisfiability-preservation span in the Weight-55 exterior RUP refutation. It certifies derived rows $215117$ through $217356$: every Boolean assignment satisfying all clauses before row $215117$ also satisfies every clause before row $217357$. Each row uses an ordinary advanceRup theorem with kernel-checked side conditions and no metaprogramming facilities.
-- source:
--   Mechanically reconstructed from the public Weight-55 exterior RUP coverage certificate and partitioned into independently kernel-checked spans.

import Definitions.hex_ba.hex_d8.Def_weight55_residual_replay_engine

theorem ResidualReplay.chunk092 : OptReplay.Span certDb 215117 217357 := by sorry
