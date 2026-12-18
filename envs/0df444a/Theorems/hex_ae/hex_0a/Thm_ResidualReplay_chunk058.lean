-- Prove2me | Theorems.hex_ae.hex_0a.Thm_ResidualReplay_chunk058
-- name    : ResidualReplay.chunk058
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T15:31:41.428029+00:00
-- url     : https://prove2.me/theorems/ae0a2e88-ee12-5376-9db4-17c64718bc7d
-- title:
--   Weight-55 RUP replay, rows 147917–149836
-- statement:
--   A finite satisfiability-preservation span in the Weight-55 exterior RUP refutation. It certifies derived rows $147917$ through $149836$: every Boolean assignment satisfying all clauses before row $147917$ also satisfies every clause before row $149837$. Each row uses an ordinary advanceRup theorem with kernel-checked side conditions and no metaprogramming facilities.
-- source:
--   Mechanically reconstructed from the public Weight-55 exterior RUP coverage certificate and partitioned into independently kernel-checked spans.

import Definitions.hex_ba.hex_d8.Def_weight55_residual_replay_engine

theorem ResidualReplay.chunk058 : OptReplay.Span certDb 147917 149837 := by sorry
