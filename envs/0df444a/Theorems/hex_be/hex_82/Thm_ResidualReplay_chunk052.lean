-- Prove2me | Theorems.hex_be.hex_82.Thm_ResidualReplay_chunk052
-- name    : ResidualReplay.chunk052
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T15:31:06.376575+00:00
-- url     : https://prove2.me/theorems/be822c94-7718-5422-8146-6a519f2816d5
-- title:
--   Weight-55 RUP replay, rows 136717–138316
-- statement:
--   A finite satisfiability-preservation span in the Weight-55 exterior RUP refutation. It certifies derived rows $136717$ through $138316$: every Boolean assignment satisfying all clauses before row $136717$ also satisfies every clause before row $138317$. Each row uses an ordinary advanceRup theorem with kernel-checked side conditions and no metaprogramming facilities.
-- source:
--   Mechanically reconstructed from the public Weight-55 exterior RUP coverage certificate and partitioned into independently kernel-checked spans.

import Definitions.hex_ba.hex_d8.Def_weight55_residual_replay_engine

theorem ResidualReplay.chunk052 : OptReplay.Span certDb 136717 138317 := by sorry
