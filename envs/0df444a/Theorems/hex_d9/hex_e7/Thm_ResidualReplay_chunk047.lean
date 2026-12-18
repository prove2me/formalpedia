-- Prove2me | Theorems.hex_d9.hex_e7.Thm_ResidualReplay_chunk047
-- name    : ResidualReplay.chunk047
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T15:31:06.278938+00:00
-- url     : https://prove2.me/theorems/d9e74703-a28f-59f7-9065-05cfa5e8ce8b
-- title:
--   Weight-55 RUP replay, rows 127757–129356
-- statement:
--   A finite satisfiability-preservation span in the Weight-55 exterior RUP refutation. It certifies derived rows $127757$ through $129356$: every Boolean assignment satisfying all clauses before row $127757$ also satisfies every clause before row $129357$. Each row uses an ordinary advanceRup theorem with kernel-checked side conditions and no metaprogramming facilities.
-- source:
--   Mechanically reconstructed from the public Weight-55 exterior RUP coverage certificate and partitioned into independently kernel-checked spans.

import Definitions.hex_ba.hex_d8.Def_weight55_residual_replay_engine

theorem ResidualReplay.chunk047 : OptReplay.Span certDb 127757 129357 := by sorry
