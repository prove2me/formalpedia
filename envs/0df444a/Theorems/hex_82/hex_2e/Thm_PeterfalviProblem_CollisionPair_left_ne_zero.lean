-- Prove2me | Theorems.hex_82.hex_2e.Thm_PeterfalviProblem_CollisionPair_left_ne_zero
-- name    : PeterfalviProblem.CollisionPair.left_ne_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T07:38:50.045727+00:00
-- url     : https://prove2.me/theorems/822ed099-44cb-46e9-b392-719dd308aa8e
-- title:
--   Collision Pair: left ne zero
-- statement:
--   The value `S` of a collision is nonzero, because `z ↦ z^{e²}` is injective and
--   `p₀ ≠ p₁`.
--
--   Source: https://github.com/yawara/peterfalvi-problem/blob/698b7ae0af649f7fad48c482aa8ff0d2d14336bb/PeterfalviProblem/Proof/PairComposition.lean#L324-L340
-- source:
--   https://github.com/yawara/peterfalvi-problem/blob/698b7ae0af649f7fad48c482aa8ff0d2d14336bb/PeterfalviProblem/Proof/PairComposition.lean#L324-L340

import Definitions.hex_08.hex_06.Def_PeterfalviProblem_Algebra_FrobeniusCyclicModule
import Definitions.hex_a8.hex_fa.Def_PeterfalviProblem_Proof_CommutingSubgroup
import Definitions.hex_18.hex_53.Def_PeterfalviProblem_Proof_PairComposition
set_option autoImplicit false
open PeterfalviProblem
variable {p q : ℕ} [Fact p.Prime] {G : Type*} [Group G]

theorem PeterfalviProblem.CollisionPair.left_ne_zero {e : ℕ}
    (hcube : ∀ z : GaloisField p q, z ^ (e * e * e) = z)
    {S S' : GaloisField p q} (hpair : CollisionPair p q e S S') : S ≠ 0 := by sorry
