-- Prove2me | Theorems.hex_c2.hex_f3.Thm_ResidualReplay_chunk145
-- name    : ResidualReplay.chunk145
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T16:21:22.359418+00:00
-- url     : https://prove2.me/theorems/c2f3cd75-8a86-57be-b580-cb8d9e839f9c
-- title:
--   Weight-55 RUP replay, rows 320077–321676
-- statement:
--   A finite satisfiability-preservation span in the Weight-55 exterior RUP refutation. It certifies derived rows $320077$ through $321676$: every Boolean assignment satisfying all clauses before row $320077$ also satisfies every clause before row $321677$. Each row uses an ordinary advanceRup theorem with kernel-checked side conditions and no metaprogramming facilities.
-- source:
--   Mechanically reconstructed from the public Weight-55 exterior RUP coverage certificate and partitioned into independently kernel-checked spans.

import Definitions.hex_ba.hex_d8.Def_weight55_residual_replay_engine

theorem ResidualReplay.chunk145 : OptReplay.Span certDb 320077 321677 := by sorry
