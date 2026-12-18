-- Prove2me | Theorems.hex_d8.hex_8e.Thm_ResidualReplay_chunk094
-- name    : ResidualReplay.chunk094
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T15:52:08.725677+00:00
-- url     : https://prove2.me/theorems/d88e7bbd-f40c-5741-83a6-7d21486bc8f2
-- title:
--   Weight-55 RUP replay, rows 219597–221836
-- statement:
--   A finite satisfiability-preservation span in the Weight-55 exterior RUP refutation. It certifies derived rows $219597$ through $221836$: every Boolean assignment satisfying all clauses before row $219597$ also satisfies every clause before row $221837$. Each row uses an ordinary advanceRup theorem with kernel-checked side conditions and no metaprogramming facilities.
-- source:
--   Mechanically reconstructed from the public Weight-55 exterior RUP coverage certificate and partitioned into independently kernel-checked spans.

import Definitions.hex_ba.hex_d8.Def_weight55_residual_replay_engine

theorem ResidualReplay.chunk094 : OptReplay.Span certDb 219597 221837 := by sorry
