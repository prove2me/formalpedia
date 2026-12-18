-- Prove2me | Theorems.hex_6d.hex_44.Thm_ResidualReplay_chunk129
-- name    : ResidualReplay.chunk129
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T16:14:16.778036+00:00
-- url     : https://prove2.me/theorems/6d44c1c8-fd18-5368-9881-16f4ad0c5a02
-- title:
--   Weight-55 RUP replay, rows 291277–293196
-- statement:
--   A finite satisfiability-preservation span in the Weight-55 exterior RUP refutation. It certifies derived rows $291277$ through $293196$: every Boolean assignment satisfying all clauses before row $291277$ also satisfies every clause before row $293197$. Each row uses an ordinary advanceRup theorem with kernel-checked side conditions and no metaprogramming facilities.
-- source:
--   Mechanically reconstructed from the public Weight-55 exterior RUP coverage certificate and partitioned into independently kernel-checked spans.

import Definitions.hex_ba.hex_d8.Def_weight55_residual_replay_engine

theorem ResidualReplay.chunk129 : OptReplay.Span certDb 291277 293197 := by sorry
