-- Prove2me | Theorems.hex_a5.hex_60.Thm_PeterfalviProblem_pow_three_mul_pow_three_eq_one
-- name    : PeterfalviProblem.pow_three_mul_pow_three_eq_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T07:33:57.782784+00:00
-- url     : https://prove2.me/theorems/a56073e3-00ab-49e1-8174-3ce9cf5789cc
-- title:
--   Peterfalvi Problem: pow three mul pow three eq one
-- statement:
--   Let `x³ = 1`, and let `c` commute with `x⁻¹ c x`. If `g = x c` satisfies `g³ = 1`, then
--   `(g x)³ = 1`.
--
--   Source: https://github.com/yawara/peterfalvi-problem/blob/698b7ae0af649f7fad48c482aa8ff0d2d14336bb/PeterfalviProblem/Proof/GroupIdentities.lean#L73-L75
-- source:
--   https://github.com/yawara/peterfalvi-problem/blob/698b7ae0af649f7fad48c482aa8ff0d2d14336bb/PeterfalviProblem/Proof/GroupIdentities.lean#L73-L75

import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.Tactic.Group
import Definitions.hex_44.hex_b6.Def_PeterfalviProblem_Proof_GroupIdentities
set_option autoImplicit false
open PeterfalviProblem
variable {G : Type*} [Group G]
variable {x c g : G}

theorem PeterfalviProblem.pow_three_mul_pow_three_eq_one (hx : x ^ 3 = 1) (h : Commute c (x⁻¹ * c * x))
    (hg : (x * c) ^ 3 = 1) : (x * c * x) ^ 3 = 1 := by sorry
