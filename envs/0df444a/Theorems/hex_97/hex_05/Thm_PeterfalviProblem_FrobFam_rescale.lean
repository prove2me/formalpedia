-- Prove2me | Theorems.hex_97.hex_05.Thm_PeterfalviProblem_FrobFam_rescale
-- name    : PeterfalviProblem.FrobFam.rescale
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T07:37:30.48183+00:00
-- url     : https://prove2.me/theorems/9705bd98-601b-5341-94ac-f5ced7badb1a
-- title:
--   Frob Fam: rescale
-- statement:
--   Rescaling by a nonzero square keeps a family Frobenius-closed.
--
--   Source: https://github.com/yawara/peterfalvi-problem/blob/698b7ae0af649f7fad48c482aa8ff0d2d14336bb/PeterfalviProblem/Proof/SkewCalculus.lean#L348-L356
-- source:
--   https://github.com/yawara/peterfalvi-problem/blob/698b7ae0af649f7fad48c482aa8ff0d2d14336bb/PeterfalviProblem/Proof/SkewCalculus.lean#L348-L356

import Definitions.hex_18.hex_53.Def_PeterfalviProblem_Proof_PairComposition
import Definitions.hex_11.hex_5d.Def_PeterfalviProblem_Proof_SkewCalculus
set_option autoImplicit false
open PeterfalviProblem
variable {p q : ℕ} [Fact p.Prime] {G : Type*} [Group G]
open PeterfalviProblem.FrobFam
variable {data : Witness p q G} {e : ℕ}

theorem PeterfalviProblem.FrobFam.rescale {A B X Y : GaloisField p q} (h : FrobFam data e A B X Y)
    {s : GaloisField p q} (hs : IsSquare s) (hs0 : s ≠ 0) :
    FrobFam data e (A * s) (B * s) (X * s ^ e) (Y * s ^ e) := by sorry
