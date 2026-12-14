-- Prove2me | Theorems.hex_77.hex_55.Thm_CapacityPositivity_GameEncoding_Table_table_promise
-- name    : CapacityPositivity.GameEncoding.Table.table_promise
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-13T16:39:31.507037+00:00
-- url     : https://prove2.me/theorems/7755a951-746c-56c2-bbea-6d1d8fdb3147
-- title:
--   A computable game table with synchronous completeness and finite POVM soundness
-- statement:
--   There is a computable map from program codes $c$ to finite two-player games $G_c$ with rational question probabilities and a common question set and answer set for the two players.
--
--   * If $c$ halts on empty input, a finite-dimensional synchronous projective strategy with normalized trace has score greater than $9/10$.
--   * If $c$ never halts, every finite-dimensional tensor product strategy with positive operator valued measurements has score at most $1/2$.
--
--   Thus the same table satisfies both bounds. This distinction is needed when a comparison witness yields general measurements even though the initial construction uses projections.
-- source:
--   Jinzhao Wang, Undecidability of positive quantum capacity, manuscript, Section IV and the proof of Theorem 1. Game reduction from Thomas Vidick, MIPRE-formalization, revision 70cbf1c, MIPRE/Foundations/Halting/CompressorProgram.lean, halting_reduction_both_of. Measurement dilation and register reindexing adapted from MIPRE (Apache-2.0).

import Definitions.hex_ec.hex_a9.Def_QPCGames
open CapacityPositivity.GameEncoding

theorem CapacityPositivity.GameEncoding.Table.table_promise : ∃ T, Table.Promise T := by sorry
