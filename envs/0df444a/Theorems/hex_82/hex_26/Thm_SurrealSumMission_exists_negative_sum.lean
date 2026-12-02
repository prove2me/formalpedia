-- Prove2me | Theorems.hex_82.hex_26.Thm_SurrealSumMission_exists_negative_sum
-- name    : SurrealSumMission_exists_negative_sum
-- status  : Open
-- author  : @opfromthestart
-- created : 2026-12-01T20:15:56.523609+00:00
-- url     : https://prove2.me/theorems/8226de80-ef46-5196-aa81-71c7b2b85ac1
-- title:
--   Some non-negative family has negative sum
-- statement:
--   No summation operator is positivity-preserving: for every $S$ there is a family $f$ with $f(n)\ge 0$ for all $n$ but $S(f)<0$. No prescribed value of $S$ on the constant-one family is used.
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

theorem SurrealSumMission_exists_negative_sum (S : SurrealSumMission_SumOp F) :
    ∃ f : ℕ → F, (∀ n, 0 ≤ f n) ∧ ¬ 0 ≤ S.S f := by sorry
