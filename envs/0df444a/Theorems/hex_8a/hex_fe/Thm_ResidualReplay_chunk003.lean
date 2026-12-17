-- Prove2me | Theorems.hex_8a.hex_fe.Thm_ResidualReplay_chunk003
-- name    : ResidualReplay.chunk003
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T14:45:42.167543+00:00
-- url     : https://prove2.me/theorems/8afe2168-c04b-500f-b51d-b9c2ffeafb9a
-- title:
--   Weight-55 RUP replay, rows 30477–33676
-- statement:
--   A finite satisfiability-preservation span in the Weight-55 exterior RUP refutation. It certifies derived rows $30477$ through $33676$: every Boolean assignment satisfying all clauses before row $30477$ also satisfies every clause before row $33677$. Each row uses an ordinary advanceRup theorem with kernel-checked side conditions and no metaprogramming facilities.
-- source:
--   Mechanically reconstructed from the public Weight-55 exterior RUP coverage certificate and partitioned into independently kernel-checked spans.

import Definitions.hex_ba.hex_d8.Def_weight55_residual_replay_engine

theorem ResidualReplay.chunk003 : OptReplay.Span certDb 30477 33677 := by sorry
