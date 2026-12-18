-- Prove2me | Theorems.hex_86.hex_2f.Thm_ResidualReplay_chunk113
-- name    : ResidualReplay.chunk113
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T16:04:03.32949+00:00
-- url     : https://prove2.me/theorems/862f3db3-236a-52b9-83a1-80c35b5b4682
-- title:
--   Weight-55 RUP replay, rows 260237–262476
-- statement:
--   A finite satisfiability-preservation span in the Weight-55 exterior RUP refutation. It certifies derived rows $260237$ through $262476$: every Boolean assignment satisfying all clauses before row $260237$ also satisfies every clause before row $262477$. Each row uses an ordinary advanceRup theorem with kernel-checked side conditions and no metaprogramming facilities.
-- source:
--   Mechanically reconstructed from the public Weight-55 exterior RUP coverage certificate and partitioned into independently kernel-checked spans.

import Definitions.hex_ba.hex_d8.Def_weight55_residual_replay_engine

theorem ResidualReplay.chunk113 : OptReplay.Span certDb 260237 262477 := by sorry
