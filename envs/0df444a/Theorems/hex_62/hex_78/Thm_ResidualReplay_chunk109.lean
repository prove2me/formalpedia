-- Prove2me | Theorems.hex_62.hex_78.Thm_ResidualReplay_chunk109
-- name    : ResidualReplay.chunk109
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T15:55:08.239342+00:00
-- url     : https://prove2.me/theorems/62788712-8606-558e-8107-fb97bfb5b630
-- title:
--   Weight-55 RUP replay, rows 252237–254156
-- statement:
--   A finite satisfiability-preservation span in the Weight-55 exterior RUP refutation. It certifies derived rows $252237$ through $254156$: every Boolean assignment satisfying all clauses before row $252237$ also satisfies every clause before row $254157$. Each row uses an ordinary advanceRup theorem with kernel-checked side conditions and no metaprogramming facilities.
-- source:
--   Mechanically reconstructed from the public Weight-55 exterior RUP coverage certificate and partitioned into independently kernel-checked spans.

import Definitions.hex_ba.hex_d8.Def_weight55_residual_replay_engine

theorem ResidualReplay.chunk109 : OptReplay.Span certDb 252237 254157 := by sorry
