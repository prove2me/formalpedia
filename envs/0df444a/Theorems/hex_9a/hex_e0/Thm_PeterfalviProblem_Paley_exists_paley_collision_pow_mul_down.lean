-- Prove2me | Theorems.hex_9a.hex_e0.Thm_PeterfalviProblem_Paley_exists_paley_collision_pow_mul_down
-- name    : PeterfalviProblem.Paley.exists_paley_collision_pow_mul_down
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T07:33:10.103016+00:00
-- url     : https://prove2.me/theorems/9ae08168-0fd5-4419-976d-1457867705c9
-- title:
--   Paley: exists paley collision pow mul down
-- statement:
--   Two distinct points of `T` with the same value of `powDiff (E²)` give two distinct points of
--   `T` with the same value of `powDiff E`. Apply `exists_paley_collision_pow_mul` to `E²` and use
--   `powDiff (E⁴) = powDiff E`.
--
--   Source: https://github.com/yawara/peterfalvi-problem/blob/698b7ae0af649f7fad48c482aa8ff0d2d14336bb/PeterfalviProblem/Algebra/PaleySet.lean#L452-L465
-- source:
--   https://github.com/yawara/peterfalvi-problem/blob/698b7ae0af649f7fad48c482aa8ff0d2d14336bb/PeterfalviProblem/Algebra/PaleySet.lean#L452-L465

import Mathlib.FieldTheory.Finite.Basic
import Definitions.hex_18.hex_e5.Def_PeterfalviProblem_Algebra_PaleySet
set_option autoImplicit false
open PeterfalviProblem PeterfalviProblem.Paley
open Finset
variable {F : Type*} [Field F]
variable {E : ℕ}

theorem PeterfalviProblem.Paley.exists_paley_collision_pow_mul_down [Fintype F] (h2 : ringChar F ≠ 2)
    (h4 : Fintype.card F % 4 = 3)
    (hE : Odd E) (hcube : ∀ z : F, z ^ (E * E * E) = z) {a b : F} (ha : a ∈ paleySet F)
    (hb : b ∈ paleySet F) (hab : a ≠ b) (hval : powDiff (E * E) a = powDiff (E * E) b) :
    ∃ c ∈ paleySet F, ∃ d ∈ paleySet F, c ≠ d ∧ powDiff E c = powDiff E d := by sorry
