-- Prove2me | Theorems.hex_c9.hex_c2.Thm_PeterfalviProblem_FrobFam_rev
-- name    : PeterfalviProblem.FrobFam.rev
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T07:39:51.486614+00:00
-- url     : https://prove2.me/theorems/c9c235a4-f4a1-4f0d-aced-cb81371ee796
-- title:
--   Frob Fam: rev
-- statement:
--   Reversal keeps a family Frobenius-closed, because `3ʲ` is odd.
--
--   Source: https://github.com/yawara/peterfalvi-problem/blob/698b7ae0af649f7fad48c482aa8ff0d2d14336bb/PeterfalviProblem/Proof/SkewCalculus.lean#L332-L338
-- source:
--   https://github.com/yawara/peterfalvi-problem/blob/698b7ae0af649f7fad48c482aa8ff0d2d14336bb/PeterfalviProblem/Proof/SkewCalculus.lean#L332-L338

import Definitions.hex_18.hex_53.Def_PeterfalviProblem_Proof_PairComposition
import Definitions.hex_11.hex_5d.Def_PeterfalviProblem_Proof_SkewCalculus
set_option autoImplicit false
open PeterfalviProblem
variable {p q : ℕ} [Fact p.Prime] {G : Type*} [Group G]
open PeterfalviProblem.FrobFam
variable {data : Witness p q G} {e : ℕ}

theorem PeterfalviProblem.FrobFam.rev (hp : p = 3) {A B X Y : GaloisField p q} (h : FrobFam data e A B X Y) :
    FrobFam data e B A (-X) (-Y) := by sorry
