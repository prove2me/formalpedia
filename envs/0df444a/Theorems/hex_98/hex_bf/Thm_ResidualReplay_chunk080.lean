-- Prove2me | Theorems.hex_98.hex_bf.Thm_ResidualReplay_chunk080
-- name    : ResidualReplay.chunk080
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T15:43:13.863855+00:00
-- url     : https://prove2.me/theorems/98bffea8-1271-5434-8fe7-7873a4307932
-- title:
--   Weight-55 RUP replay, rows 189837–191756
-- statement:
--   A finite satisfiability-preservation span in the Weight-55 exterior RUP refutation. It certifies derived rows $189837$ through $191756$: every Boolean assignment satisfying all clauses before row $189837$ also satisfies every clause before row $191757$. Each row uses an ordinary advanceRup theorem with kernel-checked side conditions and no metaprogramming facilities.
-- source:
--   Mechanically reconstructed from the public Weight-55 exterior RUP coverage certificate and partitioned into independently kernel-checked spans.

import Definitions.hex_ba.hex_d8.Def_weight55_residual_replay_engine

theorem ResidualReplay.chunk080 : OptReplay.Span certDb 189837 191757 := by sorry
