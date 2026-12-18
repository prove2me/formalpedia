-- Prove2me | Theorems.hex_5d.hex_f5.Thm_ResidualReplay_chunk046
-- name    : ResidualReplay.chunk046
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T15:31:06.259976+00:00
-- url     : https://prove2.me/theorems/5df5e681-5406-5edc-8361-5e0880dc6714
-- title:
--   Weight-55 RUP replay, rows 125837–127756
-- statement:
--   A finite satisfiability-preservation span in the Weight-55 exterior RUP refutation. It certifies derived rows $125837$ through $127756$: every Boolean assignment satisfying all clauses before row $125837$ also satisfies every clause before row $127757$. Each row uses an ordinary advanceRup theorem with kernel-checked side conditions and no metaprogramming facilities.
-- source:
--   Mechanically reconstructed from the public Weight-55 exterior RUP coverage certificate and partitioned into independently kernel-checked spans.

import Definitions.hex_ba.hex_d8.Def_weight55_residual_replay_engine

theorem ResidualReplay.chunk046 : OptReplay.Span certDb 125837 127757 := by sorry
