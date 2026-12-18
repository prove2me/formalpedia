-- Prove2me | Theorems.hex_77.hex_6f.Thm_ResidualReplay_chunk045
-- name    : ResidualReplay.chunk045
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T15:31:06.286575+00:00
-- url     : https://prove2.me/theorems/776fdeec-5d7a-5d61-b3f6-64c6a8c6c45b
-- title:
--   Weight-55 RUP replay, rows 123917–125836
-- statement:
--   A finite satisfiability-preservation span in the Weight-55 exterior RUP refutation. It certifies derived rows $123917$ through $125836$: every Boolean assignment satisfying all clauses before row $123917$ also satisfies every clause before row $125837$. Each row uses an ordinary advanceRup theorem with kernel-checked side conditions and no metaprogramming facilities.
-- source:
--   Mechanically reconstructed from the public Weight-55 exterior RUP coverage certificate and partitioned into independently kernel-checked spans.

import Definitions.hex_ba.hex_d8.Def_weight55_residual_replay_engine

theorem ResidualReplay.chunk045 : OptReplay.Span certDb 123917 125837 := by sorry
