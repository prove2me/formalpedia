-- Prove2me | Theorems.hex_80.hex_91.Thm_SurrealSumMission_indicator_sum
-- name    : SurrealSumMission_indicator_sum
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T20:06:14.163168+00:00
-- url     : https://prove2.me/theorems/8091772f-ea77-5d8d-ae92-899b82cabac0
-- title:
--   Finite-support sums of a constant block
-- statement:
--   For every summation operator, the sequence equal to $c$ at the first $N$ indices and $0$ afterwards has sum $(N:F)\,c$; in particular the sum of $N$ copies of $1$ is $(N:F)$. This follows from the unit-singleton axiom by homogeneity and additivity.
-- source:
--   Formalization derived from the surreal_ai/SurrealSum Lean project and the Conway/Gonshor cut construction.

import Mathlib
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Definitions.hex_6f.hex_d6.Def_SurrealSumMission_SurrealLike
import Definitions.hex_93.hex_dd.Def_SurrealSumMission_Cut
import Definitions.hex_ec.hex_92.Def_SurrealSumMission_SumOp

open scoped BigOperators

variable (F : Type*) [SurrealSumMission_SurrealLike F]

theorem SurrealSumMission_indicator_sum (S : SurrealSumMission_SumOp F) (c : F) (N : ℕ) :
    S.S (fun n => if n < N then c else 0) = (N : F) * c := by sorry
