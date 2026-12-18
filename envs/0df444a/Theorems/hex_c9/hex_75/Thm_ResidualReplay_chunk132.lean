-- Prove2me | Theorems.hex_c9.hex_75.Thm_ResidualReplay_chunk132
-- name    : ResidualReplay.chunk132
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T16:15:45.374638+00:00
-- url     : https://prove2.me/theorems/c9757012-3f65-5fa8-bb82-d3057279ba9e
-- title:
--   Weight-55 RUP replay, rows 296717–298636
-- statement:
--   A finite satisfiability-preservation span in the Weight-55 exterior RUP refutation. It certifies derived rows $296717$ through $298636$: every Boolean assignment satisfying all clauses before row $296717$ also satisfies every clause before row $298637$. Each row uses an ordinary advanceRup theorem with kernel-checked side conditions and no metaprogramming facilities.
-- source:
--   Mechanically reconstructed from the public Weight-55 exterior RUP coverage certificate and partitioned into independently kernel-checked spans.

import Definitions.hex_ba.hex_d8.Def_weight55_residual_replay_engine

theorem ResidualReplay.chunk132 : OptReplay.Span certDb 296717 298637 := by sorry
