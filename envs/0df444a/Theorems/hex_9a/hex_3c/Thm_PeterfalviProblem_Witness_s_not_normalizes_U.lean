-- Prove2me | Theorems.hex_9a.hex_3c.Thm_PeterfalviProblem_Witness_s_not_normalizes_U
-- name    : PeterfalviProblem.Witness.s_not_normalizes_U
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T07:33:46.465703+00:00
-- url     : https://prove2.me/theorems/9a3c3729-6aa0-52ef-ad26-39edb076c750
-- title:
--   Witness: s not normalizes U
-- statement:
--   The element `x = σ(inl 1)` does not normalize `σ(U)`. Take `u ≠ 1` in `U`. If `x`
--   normalized `σ(U)`, then `x · u · x⁻¹` would lie in `U`, which forces `u = 1`.
--
--   Source: https://github.com/yawara/peterfalvi-problem/blob/698b7ae0af649f7fad48c482aa8ff0d2d14336bb/PeterfalviProblem/Basic/Witness.lean#L142-L155
-- source:
--   https://github.com/yawara/peterfalvi-problem/blob/698b7ae0af649f7fad48c482aa8ff0d2d14336bb/PeterfalviProblem/Basic/Witness.lean#L142-L155

import Definitions.hex_0a.hex_e9.Def_PeterfalviProblem_Basic_FrobeniusGroup
import Definitions.hex_10.hex_42.Def_PeterfalviProblem_Basic_Witness
set_option autoImplicit false
open PeterfalviProblem
open scoped Pointwise
variable {p q : ℕ} [Fact p.Prime] {G : Type*} [Group G]
open PeterfalviProblem.Witness

theorem PeterfalviProblem.Witness.s_not_normalizes_U (data : Witness p q G) :
    data.s ∉ Subgroup.normalizer (data.U : Set G) := by sorry
