-- Prove2me | Theorems.hex_b9.hex_0a.Thm_PeterfalviProblem_SkewPair_comp
-- name    : PeterfalviProblem.SkewPair.comp
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T07:35:36.339342+00:00
-- url     : https://prove2.me/theorems/b90abc39-35d0-539e-9959-084ce6e0a2a2
-- title:
--   Skew Pair: comp
-- statement:
--   **Composition**: `(A, B; X₁, Y₁)` and `(B, C; X₂, Y₂)` give `(A, C; X₁ + X₂, Y₁ + Y₂)`.
--
--   Source: https://github.com/yawara/peterfalvi-problem/blob/698b7ae0af649f7fad48c482aa8ff0d2d14336bb/PeterfalviProblem/Proof/SkewCalculus.lean#L87-L93
-- source:
--   https://github.com/yawara/peterfalvi-problem/blob/698b7ae0af649f7fad48c482aa8ff0d2d14336bb/PeterfalviProblem/Proof/SkewCalculus.lean#L87-L93

import Definitions.hex_18.hex_53.Def_PeterfalviProblem_Proof_PairComposition
import Definitions.hex_11.hex_5d.Def_PeterfalviProblem_Proof_SkewCalculus
set_option autoImplicit false
open PeterfalviProblem
variable {p q : ℕ} [Fact p.Prime] {G : Type*} [Group G]
open PeterfalviProblem.SkewPair
variable {data : Witness p q G} {e : ℕ}

theorem PeterfalviProblem.SkewPair.comp {A B C X₁ Y₁ X₂ Y₂ : GaloisField p q} (h₁ : SkewPair data e A B X₁ Y₁)
    (h₂ : SkewPair data e B C X₂ Y₂) : SkewPair data e A C (X₁ + X₂) (Y₁ + Y₂) := by sorry
