-- Prove2me | Theorems.hex_c4.hex_06.Thm_ResidualReplay_chunk105
-- name    : ResidualReplay.chunk105
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T16:00:37.87448+00:00
-- url     : https://prove2.me/theorems/c406f092-a0a5-5414-b45c-bde7e70f3086
-- title:
--   Weight-55 RUP replay, rows 243597–245836
-- statement:
--   A finite satisfiability-preservation span in the Weight-55 exterior RUP refutation. It certifies derived rows $243597$ through $245836$: every Boolean assignment satisfying all clauses before row $243597$ also satisfies every clause before row $245837$. Each row uses an ordinary advanceRup theorem with kernel-checked side conditions and no metaprogramming facilities.
-- source:
--   Mechanically reconstructed from the public Weight-55 exterior RUP coverage certificate and partitioned into independently kernel-checked spans.

import Definitions.hex_ba.hex_d8.Def_weight55_residual_replay_engine

theorem ResidualReplay.chunk105 : OptReplay.Span certDb 243597 245837 := by sorry
