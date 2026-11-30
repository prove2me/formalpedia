-- Prove2me | Theorems.hex_94.hex_47.Thm_PeterfalviProblem_conjPair_aeval_of_frobenius_family
-- name    : PeterfalviProblem.conjPair_aeval_of_frobenius_family
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T07:38:49.440818+00:00
-- url     : https://prove2.me/theorems/94470f18-f1a5-4121-acb6-d9756d026748
-- title:
--   Peterfalvi Problem: conj Pair aeval of frobenius family
-- statement:
--   If `(S^{pʲ}, S'^{pʲ})` is a pair for every `j`, then `(c · S, c · S')` is a pair for every
--   polynomial `c`.
--
--   Source: https://github.com/yawara/peterfalvi-problem/blob/698b7ae0af649f7fad48c482aa8ff0d2d14336bb/PeterfalviProblem/Proof/PairComposition.lean#L403-L408
-- source:
--   https://github.com/yawara/peterfalvi-problem/blob/698b7ae0af649f7fad48c482aa8ff0d2d14336bb/PeterfalviProblem/Proof/PairComposition.lean#L403-L408

import Definitions.hex_08.hex_06.Def_PeterfalviProblem_Algebra_FrobeniusCyclicModule
import Definitions.hex_a8.hex_fa.Def_PeterfalviProblem_Proof_CommutingSubgroup
import Definitions.hex_18.hex_53.Def_PeterfalviProblem_Proof_PairComposition
set_option autoImplicit false
open PeterfalviProblem
variable {p q : ℕ} [Fact p.Prime] {G : Type*} [Group G]
open Polynomial

theorem PeterfalviProblem.conjPair_aeval_of_frobenius_family (data : Witness p q G) {e : ℕ}
    {S S' : GaloisField p q}
    (hfam : ∀ j : ℕ, ConjPair data e (S ^ p ^ j) (S' ^ p ^ j)) (c : (ZMod p)[X]) :
    ConjPair data e (aeval (frobEnd p q) c S) (aeval (frobEnd p q) c S') := by sorry
