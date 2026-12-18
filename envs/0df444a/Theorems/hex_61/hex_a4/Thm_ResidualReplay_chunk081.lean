-- Prove2me | Theorems.hex_61.hex_a4.Thm_ResidualReplay_chunk081
-- name    : ResidualReplay.chunk081
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T15:43:12.549588+00:00
-- url     : https://prove2.me/theorems/61a4514e-3d3c-56c4-aaf2-956de778f1c9
-- title:
--   Weight-55 RUP replay, rows 191757–193676
-- statement:
--   A finite satisfiability-preservation span in the Weight-55 exterior RUP refutation. It certifies derived rows $191757$ through $193676$: every Boolean assignment satisfying all clauses before row $191757$ also satisfies every clause before row $193677$. Each row uses an ordinary advanceRup theorem with kernel-checked side conditions and no metaprogramming facilities.
-- source:
--   Mechanically reconstructed from the public Weight-55 exterior RUP coverage certificate and partitioned into independently kernel-checked spans.

import Definitions.hex_ba.hex_d8.Def_weight55_residual_replay_engine

theorem ResidualReplay.chunk081 : OptReplay.Span certDb 191757 193677 := by sorry
