-- Prove2me | Theorems.hex_67.hex_ba.Thm_ResidualReplay_chunk146
-- name    : ResidualReplay.chunk146
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T16:21:28.955755+00:00
-- url     : https://prove2.me/theorems/67ba372d-f299-55cd-89cf-469fb67d7f04
-- title:
--   Weight-55 RUP replay, rows 321677–323276
-- statement:
--   A finite satisfiability-preservation span in the Weight-55 exterior RUP refutation. It certifies derived rows $321677$ through $323276$: every Boolean assignment satisfying all clauses before row $321677$ also satisfies every clause before row $323277$. Each row uses an ordinary advanceRup theorem with kernel-checked side conditions and no metaprogramming facilities.
-- source:
--   Mechanically reconstructed from the public Weight-55 exterior RUP coverage certificate and partitioned into independently kernel-checked spans.

import Definitions.hex_ba.hex_d8.Def_weight55_residual_replay_engine

theorem ResidualReplay.chunk146 : OptReplay.Span certDb 321677 323277 := by sorry
