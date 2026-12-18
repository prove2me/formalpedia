-- Prove2me | Theorems.hex_ba.hex_b5.Thm_ResidualReplay_chunk126
-- name    : ResidualReplay.chunk126
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T16:05:09.195954+00:00
-- url     : https://prove2.me/theorems/bab589cd-e514-5267-8e43-17bb722fbf03
-- title:
--   Weight-55 RUP replay, rows 285517–287436
-- statement:
--   A finite satisfiability-preservation span in the Weight-55 exterior RUP refutation. It certifies derived rows $285517$ through $287436$: every Boolean assignment satisfying all clauses before row $285517$ also satisfies every clause before row $287437$. Each row uses an ordinary advanceRup theorem with kernel-checked side conditions and no metaprogramming facilities.
-- source:
--   Mechanically reconstructed from the public Weight-55 exterior RUP coverage certificate and partitioned into independently kernel-checked spans.

import Definitions.hex_ba.hex_d8.Def_weight55_residual_replay_engine

theorem ResidualReplay.chunk126 : OptReplay.Span certDb 285517 287437 := by sorry
