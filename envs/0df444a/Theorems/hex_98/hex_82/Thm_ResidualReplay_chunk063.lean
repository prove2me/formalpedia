-- Prove2me | Theorems.hex_98.hex_82.Thm_ResidualReplay_chunk063
-- name    : ResidualReplay.chunk063
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T15:37:15.427698+00:00
-- url     : https://prove2.me/theorems/9882e98e-3296-574f-a12e-c33d47a99d0a
-- title:
--   Weight-55 RUP replay, rows 156877–158476
-- statement:
--   A finite satisfiability-preservation span in the Weight-55 exterior RUP refutation. It certifies derived rows $156877$ through $158476$: every Boolean assignment satisfying all clauses before row $156877$ also satisfies every clause before row $158477$. Each row uses an ordinary advanceRup theorem with kernel-checked side conditions and no metaprogramming facilities.
-- source:
--   Mechanically reconstructed from the public Weight-55 exterior RUP coverage certificate and partitioned into independently kernel-checked spans.

import Definitions.hex_ba.hex_d8.Def_weight55_residual_replay_engine

theorem ResidualReplay.chunk063 : OptReplay.Span certDb 156877 158477 := by sorry
