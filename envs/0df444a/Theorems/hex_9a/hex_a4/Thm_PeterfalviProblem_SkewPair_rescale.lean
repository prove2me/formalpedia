-- Prove2me | Theorems.hex_9a.hex_a4.Thm_PeterfalviProblem_SkewPair_rescale
-- name    : PeterfalviProblem.SkewPair.rescale
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T07:35:39.462678+00:00
-- url     : https://prove2.me/theorems/9aa40738-c56e-5685-a2e9-936fbf4b9884
-- title:
--   Skew Pair: rescale
-- statement:
--   **Rescaling** by a nonzero square `s`: `(A, B; X, Y)` gives `(A s, B s; X sᵉ, Y sᵉ)`.
--   Substitute `s w` for `w`.
--
--   Source: https://github.com/yawara/peterfalvi-problem/blob/698b7ae0af649f7fad48c482aa8ff0d2d14336bb/PeterfalviProblem/Proof/SkewCalculus.lean#L97-L105
-- source:
--   https://github.com/yawara/peterfalvi-problem/blob/698b7ae0af649f7fad48c482aa8ff0d2d14336bb/PeterfalviProblem/Proof/SkewCalculus.lean#L97-L105

import Definitions.hex_18.hex_53.Def_PeterfalviProblem_Proof_PairComposition
import Definitions.hex_11.hex_5d.Def_PeterfalviProblem_Proof_SkewCalculus
set_option autoImplicit false
open PeterfalviProblem
variable {p q : ℕ} [Fact p.Prime] {G : Type*} [Group G]
open PeterfalviProblem.SkewPair
variable {data : Witness p q G} {e : ℕ}

theorem PeterfalviProblem.SkewPair.rescale {A B X Y : GaloisField p q} (h : SkewPair data e A B X Y)
    {s : GaloisField p q} (hs : IsSquare s) (hs0 : s ≠ 0) :
    SkewPair data e (A * s) (B * s) (X * s ^ e) (Y * s ^ e) := by sorry
