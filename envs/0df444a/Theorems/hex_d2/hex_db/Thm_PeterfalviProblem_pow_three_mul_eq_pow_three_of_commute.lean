-- Prove2me | Theorems.hex_d2.hex_db.Thm_PeterfalviProblem_pow_three_mul_eq_pow_three_of_commute
-- name    : PeterfalviProblem.pow_three_mul_eq_pow_three_of_commute
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T07:33:48.100626+00:00
-- url     : https://prove2.me/theorems/d2db81da-3ad3-58ad-94e3-9e4c561dacfc
-- title:
--   Peterfalvi Problem: pow three mul eq pow three of commute
-- statement:
--   Let `x³ = 1`, and let `c` commute with `c^x = x⁻¹ c x`. Then `(x c x)³ = (x c)³`. Indeed
--   `(x c)³ = c^{x²} c^x c` and `(x c x)³ = c^{x²} c c^x`.
--
--   Source: https://github.com/yawara/peterfalvi-problem/blob/698b7ae0af649f7fad48c482aa8ff0d2d14336bb/PeterfalviProblem/Proof/GroupIdentities.lean#L63-L69
-- source:
--   https://github.com/yawara/peterfalvi-problem/blob/698b7ae0af649f7fad48c482aa8ff0d2d14336bb/PeterfalviProblem/Proof/GroupIdentities.lean#L63-L69

import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.Tactic.Group
import Definitions.hex_44.hex_b6.Def_PeterfalviProblem_Proof_GroupIdentities
set_option autoImplicit false
open PeterfalviProblem
variable {G : Type*} [Group G]
variable {x c g : G}

theorem PeterfalviProblem.pow_three_mul_eq_pow_three_of_commute (hx : x ^ 3 = 1)
    (h : Commute c (x⁻¹ * c * x)) : (x * c * x) ^ 3 = (x * c) ^ 3 := by sorry
