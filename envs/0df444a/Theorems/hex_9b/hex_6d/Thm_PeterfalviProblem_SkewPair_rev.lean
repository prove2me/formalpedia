-- Prove2me | Theorems.hex_9b.hex_6d.Thm_PeterfalviProblem_SkewPair_rev
-- name    : PeterfalviProblem.SkewPair.rev
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T07:36:06.467835+00:00
-- url     : https://prove2.me/theorems/9b6dc76b-099a-4ffd-b5bb-4f1c38528243
-- title:
--   Skew Pair: rev
-- statement:
--   **Reversal**: `(A, B; X, Y)` gives `(B, A; -X, -Y)`.
--
--   Source: https://github.com/yawara/peterfalvi-problem/blob/698b7ae0af649f7fad48c482aa8ff0d2d14336bb/PeterfalviProblem/Proof/SkewCalculus.lean#L79-L84
-- source:
--   https://github.com/yawara/peterfalvi-problem/blob/698b7ae0af649f7fad48c482aa8ff0d2d14336bb/PeterfalviProblem/Proof/SkewCalculus.lean#L79-L84

import Definitions.hex_18.hex_53.Def_PeterfalviProblem_Proof_PairComposition
import Definitions.hex_11.hex_5d.Def_PeterfalviProblem_Proof_SkewCalculus
set_option autoImplicit false
open PeterfalviProblem
variable {p q : ℕ} [Fact p.Prime] {G : Type*} [Group G]
open PeterfalviProblem.SkewPair
variable {data : Witness p q G} {e : ℕ}

theorem PeterfalviProblem.SkewPair.rev {A B X Y : GaloisField p q} (h : SkewPair data e A B X Y) :
    SkewPair data e B A (-X) (-Y) := by sorry
