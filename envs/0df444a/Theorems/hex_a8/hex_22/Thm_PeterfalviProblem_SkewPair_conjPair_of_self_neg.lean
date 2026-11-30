-- Prove2me | Theorems.hex_a8.hex_22.Thm_PeterfalviProblem_SkewPair_conjPair_of_self_neg
-- name    : PeterfalviProblem.SkewPair.conjPair_of_self_neg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T07:39:29.703434+00:00
-- url     : https://prove2.me/theorems/a8226338-5970-4fda-918a-aeafcbb09626
-- title:
--   Skew Pair: conj Pair of self neg
-- statement:
--   A closed loop `(A, A; X, Y)` with `-A` a nonzero square gives the conjugation pair
--   `(Y (-A)^{-e}, X (-A)^{-e})`.
--
--   Source: https://github.com/yawara/peterfalvi-problem/blob/698b7ae0af649f7fad48c482aa8ff0d2d14336bb/PeterfalviProblem/Proof/SkewCalculus.lean#L151-L154
-- source:
--   https://github.com/yawara/peterfalvi-problem/blob/698b7ae0af649f7fad48c482aa8ff0d2d14336bb/PeterfalviProblem/Proof/SkewCalculus.lean#L151-L154

import Definitions.hex_18.hex_53.Def_PeterfalviProblem_Proof_PairComposition
import Definitions.hex_11.hex_5d.Def_PeterfalviProblem_Proof_SkewCalculus
set_option autoImplicit false
open PeterfalviProblem
variable {p q : ℕ} [Fact p.Prime] {G : Type*} [Group G]
open PeterfalviProblem.SkewPair
variable {data : Witness p q G} {e : ℕ}

theorem PeterfalviProblem.SkewPair.conjPair_of_self_neg {A X Y : GaloisField p q} (h : SkewPair data e A A X Y)
    (hA : IsSquare (-A)) (hA0 : A ≠ 0) :
    ConjPair data e (Y * ((-A) ^ e)⁻¹) (X * ((-A) ^ e)⁻¹) := by sorry
