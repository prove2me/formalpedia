-- Prove2me | Theorems.hex_96.hex_40.Thm_PeterfalviProblem_inv_mul_conj_mem_Q
-- name    : PeterfalviProblem.inv_mul_conj_mem_Q
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T07:31:49.150175+00:00
-- url     : https://prove2.me/theorems/96400ef0-8868-4563-9d79-427d8ba4ebaa
-- title:
--   Peterfalvi Problem: inv mul conj mem Q
-- statement:
--   `c = x⁻¹ (y x y⁻¹)` lies in `Q`: it is the product of `x⁻¹ y x ∈ Q` and `y⁻¹ ∈ Q`.
--
--   Source: https://github.com/yawara/peterfalvi-problem/blob/698b7ae0af649f7fad48c482aa8ff0d2d14336bb/PeterfalviProblem/Proof/CubeRelation.lean#L41-L49
-- source:
--   https://github.com/yawara/peterfalvi-problem/blob/698b7ae0af649f7fad48c482aa8ff0d2d14336bb/PeterfalviProblem/Proof/CubeRelation.lean#L41-L49

import Definitions.hex_10.hex_42.Def_PeterfalviProblem_Basic_Witness
import Definitions.hex_44.hex_b6.Def_PeterfalviProblem_Proof_GroupIdentities
import Definitions.hex_8c.hex_97.Def_PeterfalviProblem_Proof_CubeRelation
set_option autoImplicit false
open PeterfalviProblem
variable {p q : ℕ} [Fact p.Prime] {G : Type*} [Group G]

theorem PeterfalviProblem.inv_mul_conj_mem_Q (data : Witness p q G) :
    data.s⁻¹ * MulAut.conj data.y data.s ∈ data.Q := by sorry
