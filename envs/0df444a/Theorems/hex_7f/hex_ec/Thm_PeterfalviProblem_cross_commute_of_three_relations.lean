-- Prove2me | Theorems.hex_7f.hex_ec.Thm_PeterfalviProblem_cross_commute_of_three_relations
-- name    : PeterfalviProblem.cross_commute_of_three_relations
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T07:33:58.303456+00:00
-- url     : https://prove2.me/theorems/7fec1ae7-e9a1-4700-8c85-e3360845f765
-- title:
--   Peterfalvi Problem: cross commute of three relations
-- statement:
--   Suppose that `a₂ a₁ a₀ = 1`, `b₂ b₁ b₀ = 1` and `(a₂ b₂)(a₁ b₁)(a₀ b₀) = 1`, and that
--   `a₁ b₁ = b₁ a₁` and `a₀ b₀ = b₀ a₀`. Then `a₁ b₀ = b₀ a₁`.
--
--   Solve the first two relations for `a₂` and `b₂`. Then the third relation becomes
--   `(a₁ b₁)(a₀ b₀) = (b₁ b₀)(a₁ a₀)`. Cancel `b₁` on the left and `a₀` on the right, using the two
--   commutations.
--
--   Source: https://github.com/yawara/peterfalvi-problem/blob/698b7ae0af649f7fad48c482aa8ff0d2d14336bb/PeterfalviProblem/Proof/GroupIdentities.lean#L131-L156
-- source:
--   https://github.com/yawara/peterfalvi-problem/blob/698b7ae0af649f7fad48c482aa8ff0d2d14336bb/PeterfalviProblem/Proof/GroupIdentities.lean#L131-L156

import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.Tactic.Group
import Definitions.hex_44.hex_b6.Def_PeterfalviProblem_Proof_GroupIdentities
set_option autoImplicit false
open PeterfalviProblem
variable {G : Type*} [Group G]
variable {a₀ a₁ a₂ b₀ b₁ b₂ : G}

theorem PeterfalviProblem.cross_commute_of_three_relations (ha : a₂ * a₁ * a₀ = 1) (hb : b₂ * b₁ * b₀ = 1)
    (hab : a₂ * b₂ * (a₁ * b₁) * (a₀ * b₀) = 1) (h₁ : a₁ * b₁ = b₁ * a₁)
    (h₀ : a₀ * b₀ = b₀ * a₀) : a₁ * b₀ = b₀ * a₁ := by sorry
