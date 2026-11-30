-- Prove2me | Theorems.hex_8d.hex_d6.Thm_PeterfalviProblem_exists_collisionPair_of_sub_ne_zero
-- name    : PeterfalviProblem.exists_collisionPair_of_sub_ne_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T07:35:07.246698+00:00
-- url     : https://prove2.me/theorems/8dd66bbc-8833-4479-89a6-df0cdf14c1a1
-- title:
--   Peterfalvi Problem: exists collision Pair of sub ne zero
-- statement:
--   The condition that `δ` be a square costs nothing. Let `p₀ = p₁ + 1` and `r₀ = r₁ + 1` be
--   norm-one units with `p₀ᵉ - p₁ᵉ = r₀ᵉ - r₁ᵉ` and `r₀ᵉ - p₀ᵉ ≠ 0`. Since `-1` is not a square,
--   exactly one of `r₀ᵉ - p₀ᵉ` and `p₀ᵉ - r₀ᵉ` is a square. So one of the two orders of the points
--   gives a `CollisionPair`.
--
--   Source: https://github.com/yawara/peterfalvi-problem/blob/698b7ae0af649f7fad48c482aa8ff0d2d14336bb/PeterfalviProblem/Proof/PairComposition.lean#L71-L94
-- source:
--   https://github.com/yawara/peterfalvi-problem/blob/698b7ae0af649f7fad48c482aa8ff0d2d14336bb/PeterfalviProblem/Proof/PairComposition.lean#L71-L94

import Definitions.hex_08.hex_06.Def_PeterfalviProblem_Algebra_FrobeniusCyclicModule
import Definitions.hex_a8.hex_fa.Def_PeterfalviProblem_Proof_CommutingSubgroup
import Definitions.hex_18.hex_53.Def_PeterfalviProblem_Proof_PairComposition
set_option autoImplicit false
open PeterfalviProblem
variable {p q : ℕ} [Fact p.Prime] {G : Type*} [Group G]

theorem PeterfalviProblem.exists_collisionPair_of_sub_ne_zero (hp : p = 3) (hq : q ≠ 0) (hqodd : Odd q) {e : ℕ}
    (p₀ p₁ r₀ r₁ : normOneUnits p q)
    (hpp : normOneVal p₀ = normOneVal p₁ + 1) (hrr : normOneVal r₀ = normOneVal r₁ + 1)
    (hcoll : normOneVal p₀ ^ e - normOneVal p₁ ^ e = normOneVal r₀ ^ e - normOneVal r₁ ^ e)
    (hd : normOneVal r₀ ^ e - normOneVal p₀ ^ e ≠ 0) :
    ∃ S S', CollisionPair p q e S S' := by sorry
