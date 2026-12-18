-- Prove2me | Theorems.hex_d7.hex_d7.Thm_ResidualReplay_chunk120
-- name    : ResidualReplay.chunk120
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T16:05:24.908565+00:00
-- url     : https://prove2.me/theorems/d7d77607-07c1-5c4f-9b6e-8cfa30bf8de8
-- title:
--   Weight-55 RUP replay, rows 273357–275276
-- statement:
--   A finite satisfiability-preservation span in the Weight-55 exterior RUP refutation. It certifies derived rows $273357$ through $275276$: every Boolean assignment satisfying all clauses before row $273357$ also satisfies every clause before row $275277$. Each row uses an ordinary advanceRup theorem with kernel-checked side conditions and no metaprogramming facilities.
-- source:
--   Mechanically reconstructed from the public Weight-55 exterior RUP coverage certificate and partitioned into independently kernel-checked spans.

import Definitions.hex_ba.hex_d8.Def_weight55_residual_replay_engine

theorem ResidualReplay.chunk120 : OptReplay.Span certDb 273357 275277 := by sorry
