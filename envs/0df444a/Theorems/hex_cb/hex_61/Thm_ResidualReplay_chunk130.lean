-- Prove2me | Theorems.hex_cb.hex_61.Thm_ResidualReplay_chunk130
-- name    : ResidualReplay.chunk130
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T16:14:23.86503+00:00
-- url     : https://prove2.me/theorems/cb61a448-854b-55d9-a518-cf9f61823c9f
-- title:
--   Weight-55 RUP replay, rows 293197–294796
-- statement:
--   A finite satisfiability-preservation span in the Weight-55 exterior RUP refutation. It certifies derived rows $293197$ through $294796$: every Boolean assignment satisfying all clauses before row $293197$ also satisfies every clause before row $294797$. Each row uses an ordinary advanceRup theorem with kernel-checked side conditions and no metaprogramming facilities.
-- source:
--   Mechanically reconstructed from the public Weight-55 exterior RUP coverage certificate and partitioned into independently kernel-checked spans.

import Definitions.hex_ba.hex_d8.Def_weight55_residual_replay_engine

theorem ResidualReplay.chunk130 : OptReplay.Span certDb 293197 294797 := by sorry
