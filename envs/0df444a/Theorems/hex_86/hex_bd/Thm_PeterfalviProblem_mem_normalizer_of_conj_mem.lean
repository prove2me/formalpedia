-- Prove2me | Theorems.hex_86.hex_bd.Thm_PeterfalviProblem_mem_normalizer_of_conj_mem
-- name    : PeterfalviProblem.mem_normalizer_of_conj_mem
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T07:42:34.060835+00:00
-- url     : https://prove2.me/theorems/86bd987f-84e8-4f07-92b2-e7c37f65d64d
-- title:
--   Peterfalvi Problem: mem normalizer of conj mem
-- statement:
--   If conjugation by `x` and by `x⁻¹` both map `H` into itself, then `x` normalizes `H`.
--
--   Source: https://github.com/yawara/peterfalvi-problem/blob/698b7ae0af649f7fad48c482aa8ff0d2d14336bb/PeterfalviProblem/SL2Example.lean#L52-L59
-- source:
--   https://github.com/yawara/peterfalvi-problem/blob/698b7ae0af649f7fad48c482aa8ff0d2d14336bb/PeterfalviProblem/SL2Example.lean#L52-L59

import Mathlib.Algebra.CharP.Two
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Definitions.hex_0a.hex_e9.Def_PeterfalviProblem_Basic_FrobeniusGroup
import Definitions.hex_e4.hex_b5.Def_PeterfalviProblem_SL2Example
set_option autoImplicit false
open PeterfalviProblem
open Matrix
open scoped Pointwise

theorem PeterfalviProblem.mem_normalizer_of_conj_mem {G : Type*} [Group G] {H : Subgroup G} {x : G}
    (h₁ : ∀ n ∈ H, x * n * x⁻¹ ∈ H) (h₂ : ∀ n ∈ H, x⁻¹ * n * x ∈ H) :
    x ∈ Subgroup.normalizer (H : Set G) := by sorry
