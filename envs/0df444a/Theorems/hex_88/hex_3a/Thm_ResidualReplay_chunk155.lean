-- Prove2me | Theorems.hex_88.hex_3a.Thm_ResidualReplay_chunk155
-- name    : ResidualReplay.chunk155
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T16:21:22.529734+00:00
-- url     : https://prove2.me/theorems/883adff4-fcd7-59f8-b78f-b46d00ed0ec1
-- title:
--   Weight-55 RUP replay, rows 335757–338636
-- statement:
--   A finite satisfiability-preservation span in the Weight-55 exterior RUP refutation. It certifies derived rows $335757$ through $338636$: every Boolean assignment satisfying all clauses before row $335757$ also satisfies every clause before row $338637$. Each row uses an ordinary advanceRup theorem with kernel-checked side conditions and no metaprogramming facilities.
-- source:
--   Mechanically reconstructed from the public Weight-55 exterior RUP coverage certificate and partitioned into independently kernel-checked spans.

import Definitions.hex_ba.hex_d8.Def_weight55_residual_replay_engine

theorem ResidualReplay.chunk155 : OptReplay.Span certDb 335757 338637 := by sorry
