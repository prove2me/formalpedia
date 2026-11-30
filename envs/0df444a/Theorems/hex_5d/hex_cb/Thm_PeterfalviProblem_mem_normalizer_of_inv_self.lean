-- Prove2me | Theorems.hex_5d.hex_cb.Thm_PeterfalviProblem_mem_normalizer_of_inv_self
-- name    : PeterfalviProblem.mem_normalizer_of_inv_self
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T07:32:29.580578+00:00
-- url     : https://prove2.me/theorems/5dcb658b-d4f3-46a4-9048-b8ed9e2bbe26
-- title:
--   Peterfalvi Problem: mem normalizer of inv self
-- statement:
--   If `x⁻¹ = x`, it is enough to check one inclusion.
--
--   Source: https://github.com/yawara/peterfalvi-problem/blob/698b7ae0af649f7fad48c482aa8ff0d2d14336bb/PeterfalviProblem/SL2Example.lean#L62-L67
-- source:
--   https://github.com/yawara/peterfalvi-problem/blob/698b7ae0af649f7fad48c482aa8ff0d2d14336bb/PeterfalviProblem/SL2Example.lean#L62-L67

import Mathlib.Algebra.CharP.Two
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Definitions.hex_0a.hex_e9.Def_PeterfalviProblem_Basic_FrobeniusGroup
import Definitions.hex_e4.hex_b5.Def_PeterfalviProblem_SL2Example
set_option autoImplicit false
open PeterfalviProblem
open Matrix
open scoped Pointwise

theorem PeterfalviProblem.mem_normalizer_of_inv_self {G : Type*} [Group G] {H : Subgroup G} {x : G} (hx : x⁻¹ = x)
    (h : ∀ n ∈ H, x * n * x⁻¹ ∈ H) : x ∈ Subgroup.normalizer (H : Set G) := by sorry
