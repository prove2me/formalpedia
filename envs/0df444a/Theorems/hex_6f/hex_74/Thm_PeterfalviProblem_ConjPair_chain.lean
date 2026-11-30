-- Prove2me | Theorems.hex_6f.hex_74.Thm_PeterfalviProblem_ConjPair_chain
-- name    : PeterfalviProblem.ConjPair.chain
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T07:38:46.833673+00:00
-- url     : https://prove2.me/theorems/6f747ed4-05b4-5259-a67a-5e812a30af4a
-- title:
--   Conj Pair: chain
-- statement:
--   **Chain reversal.** Pairs `(s, s')` and `(s', s'')` give the pair `(s'', s)`. Conjugating the
--   first relation by `a(v)` and using the second gives `a(v)² · b(s vᵉ) · a(v)⁻² = b(s'' vᵉ)`, and
--   `a(v)² = a(v)⁻¹`.
--
--   Source: https://github.com/yawara/peterfalvi-problem/blob/698b7ae0af649f7fad48c482aa8ff0d2d14336bb/PeterfalviProblem/Proof/PairComposition.lean#L350-L386
-- source:
--   https://github.com/yawara/peterfalvi-problem/blob/698b7ae0af649f7fad48c482aa8ff0d2d14336bb/PeterfalviProblem/Proof/PairComposition.lean#L350-L386

import Definitions.hex_08.hex_06.Def_PeterfalviProblem_Algebra_FrobeniusCyclicModule
import Definitions.hex_a8.hex_fa.Def_PeterfalviProblem_Proof_CommutingSubgroup
import Definitions.hex_18.hex_53.Def_PeterfalviProblem_Proof_PairComposition
set_option autoImplicit false
open PeterfalviProblem
variable {p q : ℕ} [Fact p.Prime] {G : Type*} [Group G]

theorem PeterfalviProblem.ConjPair.chain (data : Witness p q G) (hp : p = 3)
    {e : ℕ} {s s' s'' : GaloisField p q}
    (h₁ : ConjPair data e s s') (h₂ : ConjPair data e s' s'') :
    ConjPair data e s'' s := by sorry
