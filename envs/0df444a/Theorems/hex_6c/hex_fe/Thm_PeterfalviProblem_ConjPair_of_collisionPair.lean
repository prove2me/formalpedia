-- Prove2me | Theorems.hex_6c.hex_fe.Thm_PeterfalviProblem_ConjPair_of_collisionPair
-- name    : PeterfalviProblem.ConjPair.of_collisionPair
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T07:38:54.078584+00:00
-- url     : https://prove2.me/theorems/6cfe91db-e1d1-48ec-9983-c12c99868c82
-- title:
--   Conj Pair: of collision Pair
-- statement:
--   **A collision gives a conjugation pair** `(S, S')`. Substitute `v = δ zᵉ` in
--   `layerFieldHom_one_conj`. As `z` runs over the norm-one units, so does `v`, because `δ` is a
--   square and `z ↦ zᵉ` is a bijection.
--
--   Source: https://github.com/yawara/peterfalvi-problem/blob/698b7ae0af649f7fad48c482aa8ff0d2d14336bb/PeterfalviProblem/Proof/PairComposition.lean#L246-L303
-- source:
--   https://github.com/yawara/peterfalvi-problem/blob/698b7ae0af649f7fad48c482aa8ff0d2d14336bb/PeterfalviProblem/Proof/PairComposition.lean#L246-L303

import Definitions.hex_08.hex_06.Def_PeterfalviProblem_Algebra_FrobeniusCyclicModule
import Definitions.hex_a8.hex_fa.Def_PeterfalviProblem_Proof_CommutingSubgroup
import Definitions.hex_18.hex_53.Def_PeterfalviProblem_Proof_PairComposition
set_option autoImplicit false
open PeterfalviProblem
variable {p q : ℕ} [Fact p.Prime] {G : Type*} [Group G]

theorem PeterfalviProblem.ConjPair.of_collisionPair (data : Witness p q G) (hp : p = 3) (hq : q ≠ 0)
    {e : ℕ} (hexp : ∀ w ∈ data.U, conjGen data * w = w ^ e * conjGen data)
    {S S' : GaloisField p q} (hpair : CollisionPair p q e S S') : ConjPair data e S S' := by sorry
