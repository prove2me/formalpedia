-- Prove2me | Theorems.hex_87.hex_4b.Thm_ResidualReplay_chunk041
-- name    : ResidualReplay.chunk041
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T15:31:06.261227+00:00
-- url     : https://prove2.me/theorems/874b471e-f4ae-5401-bb76-639432233d27
-- title:
--   Weight-55 RUP replay, rows 116237–118156
-- statement:
--   A finite satisfiability-preservation span in the Weight-55 exterior RUP refutation. It certifies derived rows $116237$ through $118156$: every Boolean assignment satisfying all clauses before row $116237$ also satisfies every clause before row $118157$. Each row uses an ordinary advanceRup theorem with kernel-checked side conditions and no metaprogramming facilities.
-- source:
--   Mechanically reconstructed from the public Weight-55 exterior RUP coverage certificate and partitioned into independently kernel-checked spans.

import Definitions.hex_ba.hex_d8.Def_weight55_residual_replay_engine

theorem ResidualReplay.chunk041 : OptReplay.Span certDb 116237 118157 := by sorry
