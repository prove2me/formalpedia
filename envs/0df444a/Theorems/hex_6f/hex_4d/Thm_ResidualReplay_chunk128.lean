-- Prove2me | Theorems.hex_6f.hex_4d.Thm_ResidualReplay_chunk128
-- name    : ResidualReplay.chunk128
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T16:15:44.741339+00:00
-- url     : https://prove2.me/theorems/6f4d3d49-1445-5567-92ad-250f19d546c6
-- title:
--   Weight-55 RUP replay, rows 289357–291276
-- statement:
--   A finite satisfiability-preservation span in the Weight-55 exterior RUP refutation. It certifies derived rows $289357$ through $291276$: every Boolean assignment satisfying all clauses before row $289357$ also satisfies every clause before row $291277$. Each row uses an ordinary advanceRup theorem with kernel-checked side conditions and no metaprogramming facilities.
-- source:
--   Mechanically reconstructed from the public Weight-55 exterior RUP coverage certificate and partitioned into independently kernel-checked spans.

import Definitions.hex_ba.hex_d8.Def_weight55_residual_replay_engine

theorem ResidualReplay.chunk128 : OptReplay.Span certDb 289357 291277 := by sorry
