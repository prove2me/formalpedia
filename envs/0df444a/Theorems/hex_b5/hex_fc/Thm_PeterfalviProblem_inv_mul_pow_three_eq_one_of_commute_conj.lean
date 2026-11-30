-- Prove2me | Theorems.hex_b5.hex_fc.Thm_PeterfalviProblem_inv_mul_pow_three_eq_one_of_commute_conj
-- name    : PeterfalviProblem.inv_mul_pow_three_eq_one_of_commute_conj
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T07:33:53.858145+00:00
-- url     : https://prove2.me/theorems/b5fce25b-7a3d-43fe-8c61-b4f0c39fbfe9
-- title:
--   Peterfalvi Problem: inv mul pow three eq one of commute conj
-- statement:
--   Let `g³ = 1` and `(g x)³ = 1`, and let `x` commute with `x^g = g⁻¹ x g`. Then
--   `(x⁻¹ g)³ = 1`.
--
--   The relation `(g x)³ = 1` says `x^{g²} · x^g · x = 1`. A cyclic shift gives
--   `x · x^{g²} · x^g = 1`. The hypothesis, conjugated by `g`, lets us swap the last two factors. This
--   gives `x · x^g · x^{g²} = 1`, which says `(g x⁻¹)³ = 1`. Finally, `x⁻¹ g` is conjugate to
--   `g x⁻¹`.
--
--   Source: https://github.com/yawara/peterfalvi-problem/blob/698b7ae0af649f7fad48c482aa8ff0d2d14336bb/PeterfalviProblem/Proof/GroupIdentities.lean#L84-L117
-- source:
--   https://github.com/yawara/peterfalvi-problem/blob/698b7ae0af649f7fad48c482aa8ff0d2d14336bb/PeterfalviProblem/Proof/GroupIdentities.lean#L84-L117

import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.Tactic.Group
import Definitions.hex_44.hex_b6.Def_PeterfalviProblem_Proof_GroupIdentities
set_option autoImplicit false
open PeterfalviProblem
variable {G : Type*} [Group G]
variable {x c g : G}

theorem PeterfalviProblem.inv_mul_pow_three_eq_one_of_commute_conj (hg : g ^ 3 = 1) (hgx : (g * x) ^ 3 = 1)
    (hcomm : x * (g⁻¹ * x * g) = (g⁻¹ * x * g) * x) : (x⁻¹ * g) ^ 3 = 1 := by sorry
