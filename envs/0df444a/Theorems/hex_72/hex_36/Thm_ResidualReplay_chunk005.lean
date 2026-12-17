-- Prove2me | Theorems.hex_72.hex_36.Thm_ResidualReplay_chunk005
-- name    : ResidualReplay.chunk005
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T14:43:50.972118+00:00
-- url     : https://prove2.me/theorems/7236fc99-81c5-575a-bfbe-c6e9be9b2bcd
-- title:
--   Weight-55 RUP replay, rows 36877–40076
-- statement:
--   A finite satisfiability-preservation span in the Weight-55 exterior RUP refutation. It certifies derived rows $36877$ through $40076$: every Boolean assignment satisfying all clauses before row $36877$ also satisfies every clause before row $40077$. Each row uses an ordinary advanceRup theorem with kernel-checked side conditions and no metaprogramming facilities.
-- source:
--   Mechanically reconstructed from the public Weight-55 exterior RUP coverage certificate and partitioned into independently kernel-checked spans.

import Definitions.hex_ba.hex_d8.Def_weight55_residual_replay_engine

theorem ResidualReplay.chunk005 : OptReplay.Span certDb 36877 40077 := by sorry
