-- Prove2me | Theorems.hex_4b.hex_6f.Thm_SurrealSumMission_sum_sub
-- name    : SurrealSumMission_sum_sub
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T20:15:46.693697+00:00
-- url     : https://prove2.me/theorems/4b6fc166-70c9-58cb-89bc-711421906076
-- title:
--   The sum of a pointwise difference
-- statement:
--   For every pair of families $f,g$, the sum of their pointwise difference is the difference of their sums: $S(f-g)=S(f)-S(g)$.
-- source:
--   Formalization derived from the SurrealSum Lean project and surgenclass.tex.

import Mathlib
import Mathlib.SetTheory.Ordinal.Basic
import Definitions.hex_6f.hex_d6.Def_SurrealSumMission_SurrealLike
import Definitions.hex_93.hex_dd.Def_SurrealSumMission_Cut
import Definitions.hex_ec.hex_92.Def_SurrealSumMission_SumOp
import Definitions.hex_54.hex_79.Def_SurrealSumMission_GeneticFunction
import Definitions.hex_04.hex_17.Def_SurrealSumMission_OrdinalLike

variable (F : Type*) [SurrealSumMission_SurrealLike F]

theorem SurrealSumMission_sum_sub (S : SurrealSumMission_SumOp F) (f g : ℕ → F) :
    S.S (fun n => f n - g n) = S.S f - S.S g := by sorry
