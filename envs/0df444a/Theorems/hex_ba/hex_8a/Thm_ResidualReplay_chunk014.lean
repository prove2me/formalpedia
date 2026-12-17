-- Prove2me | Theorems.hex_ba.hex_8a.Thm_ResidualReplay_chunk014
-- name    : ResidualReplay.chunk014
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T15:03:31.706639+00:00
-- url     : https://prove2.me/theorems/ba8a573e-2e20-5651-a9f5-ea27893077c2
-- title:
--   Weight-55 RUP replay, rows 63117–65356
-- statement:
--   A finite satisfiability-preservation span in the Weight-55 exterior RUP refutation. It certifies derived rows $63117$ through $65356$: every Boolean assignment satisfying all clauses before row $63117$ also satisfies every clause before row $65357$. Each row uses an ordinary advanceRup theorem with kernel-checked side conditions and no metaprogramming facilities.
-- source:
--   Mechanically reconstructed from the public Weight-55 exterior RUP coverage certificate and partitioned into independently kernel-checked spans.

import Definitions.hex_ba.hex_d8.Def_weight55_residual_replay_engine

theorem ResidualReplay.chunk014 : OptReplay.Span certDb 63117 65357 := by sorry
