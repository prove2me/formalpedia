-- Prove2me | Theorems.hex_8a.hex_65.Thm_PeterfalviProblem_not_isSquare_neg_one_galois
-- name    : PeterfalviProblem.not_isSquare_neg_one_galois
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T07:30:23.482896+00:00
-- url     : https://prove2.me/theorems/8a6545cf-b362-5f60-99ee-96f5d6b24622
-- title:
--   Peterfalvi Problem: not is Square neg one galois
-- statement:
--   `-1` is not a square in `𝔽_{3^q}` when `q` is odd, because `3^q ≡ 3 (mod 4)`.
--
--   Source: https://github.com/yawara/peterfalvi-problem/blob/698b7ae0af649f7fad48c482aa8ff0d2d14336bb/PeterfalviProblem/Basic/NormOneUnits.lean#L161-L168
-- source:
--   https://github.com/yawara/peterfalvi-problem/blob/698b7ae0af649f7fad48c482aa8ff0d2d14336bb/PeterfalviProblem/Basic/NormOneUnits.lean#L161-L168

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.Finite.Trace
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Definitions.hex_18.hex_e5.Def_PeterfalviProblem_Algebra_PaleySet
import Definitions.hex_30.hex_6e.Def_PeterfalviProblem_Statement
import Definitions.hex_2f.hex_45.Def_PeterfalviProblem_Basic_NormOneUnits
set_option autoImplicit false
open PeterfalviProblem
variable (p q : ℕ)
variable {p q}

theorem PeterfalviProblem.not_isSquare_neg_one_galois [Fact p.Prime] (hp : p = 3) (hq0 : q ≠ 0) (hqodd : Odd q) :
    ¬IsSquare (-1 : GaloisField p q) := by sorry
