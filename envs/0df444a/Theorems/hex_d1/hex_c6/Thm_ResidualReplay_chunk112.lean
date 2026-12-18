-- Prove2me | Theorems.hex_d1.hex_c6.Thm_ResidualReplay_chunk112
-- name    : ResidualReplay.chunk112
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T16:02:14.726588+00:00
-- url     : https://prove2.me/theorems/d1c6517b-e4a7-54aa-b849-88e09eceb74e
-- title:
--   Weight-55 RUP replay, rows 257997–260236
-- statement:
--   A finite satisfiability-preservation span in the Weight-55 exterior RUP refutation. It certifies derived rows $257997$ through $260236$: every Boolean assignment satisfying all clauses before row $257997$ also satisfies every clause before row $260237$. Each row uses an ordinary advanceRup theorem with kernel-checked side conditions and no metaprogramming facilities.
-- source:
--   Mechanically reconstructed from the public Weight-55 exterior RUP coverage certificate and partitioned into independently kernel-checked spans.

import Definitions.hex_ba.hex_d8.Def_weight55_residual_replay_engine

theorem ResidualReplay.chunk112 : OptReplay.Span certDb 257997 260237 := by sorry
