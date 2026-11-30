-- Prove2me | Theorems.hex_95.hex_47.Thm_PeterfalviProblem_CollisionPair_frobenius
-- name    : PeterfalviProblem.CollisionPair.frobenius
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T07:38:35.572103+00:00
-- url     : https://prove2.me/theorems/9547fe5e-7f0a-495f-a82f-6ef58bf00556
-- title:
--   Collision Pair: frobenius
-- statement:
--   Collisions are stable under the Frobenius map. In characteristic `p`, the map `a ↦ a^p` is a
--   ring homomorphism. So it sends a collision to a collision, and it raises `S` and `S'` to the
--   `p`-th power.
--
--   Source: https://github.com/yawara/peterfalvi-problem/blob/698b7ae0af649f7fad48c482aa8ff0d2d14336bb/PeterfalviProblem/Proof/PairComposition.lean#L99-L118
-- source:
--   https://github.com/yawara/peterfalvi-problem/blob/698b7ae0af649f7fad48c482aa8ff0d2d14336bb/PeterfalviProblem/Proof/PairComposition.lean#L99-L118

import Definitions.hex_08.hex_06.Def_PeterfalviProblem_Algebra_FrobeniusCyclicModule
import Definitions.hex_a8.hex_fa.Def_PeterfalviProblem_Proof_CommutingSubgroup
import Definitions.hex_18.hex_53.Def_PeterfalviProblem_Proof_PairComposition
set_option autoImplicit false
open PeterfalviProblem
variable {p q : ℕ} [Fact p.Prime] {G : Type*} [Group G]

theorem PeterfalviProblem.CollisionPair.frobenius {e : ℕ} {S S' : GaloisField p q}
    (h : CollisionPair p q e S S') : CollisionPair p q e (S ^ p) (S' ^ p) := by sorry
