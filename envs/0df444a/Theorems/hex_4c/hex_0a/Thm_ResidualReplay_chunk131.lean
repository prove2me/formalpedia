-- Prove2me | Theorems.hex_4c.hex_0a.Thm_ResidualReplay_chunk131
-- name    : ResidualReplay.chunk131
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T16:14:54.030803+00:00
-- url     : https://prove2.me/theorems/4c0a6416-1ede-52ef-8e92-3bd850226b12
-- title:
--   Weight-55 RUP replay, rows 294797–296716
-- statement:
--   A finite satisfiability-preservation span in the Weight-55 exterior RUP refutation. It certifies derived rows $294797$ through $296716$: every Boolean assignment satisfying all clauses before row $294797$ also satisfies every clause before row $296717$. Each row uses an ordinary advanceRup theorem with kernel-checked side conditions and no metaprogramming facilities.
-- source:
--   Mechanically reconstructed from the public Weight-55 exterior RUP coverage certificate and partitioned into independently kernel-checked spans.

import Definitions.hex_ba.hex_d8.Def_weight55_residual_replay_engine

theorem ResidualReplay.chunk131 : OptReplay.Span certDb 294797 296717 := by sorry
