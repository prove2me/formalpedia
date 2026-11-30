-- Prove2me | Theorems.hex_4c.hex_aa.Thm_PeterfalviProblem_not_isSquare_of_isSquare_neg
-- name    : PeterfalviProblem.not_isSquare_of_isSquare_neg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T07:30:28.89637+00:00
-- url     : https://prove2.me/theorems/4caa593c-f407-4c5e-8d6f-a7c9b0e72662
-- title:
--   Peterfalvi Problem: not is Square of is Square neg
-- statement:
--   When `-1` is a non-square, `a` and `-a` are never both squares.
--
--   Source: https://github.com/yawara/peterfalvi-problem/blob/698b7ae0af649f7fad48c482aa8ff0d2d14336bb/PeterfalviProblem/Basic/NormOneUnits.lean#L181-L187
-- source:
--   https://github.com/yawara/peterfalvi-problem/blob/698b7ae0af649f7fad48c482aa8ff0d2d14336bb/PeterfalviProblem/Basic/NormOneUnits.lean#L181-L187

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

theorem PeterfalviProblem.not_isSquare_of_isSquare_neg {F : Type*} [Field F]
    (hneg1 : ¬IsSquare (-1 : F)) {a : F} (ha : a ≠ 0) (h : IsSquare (-a)) :
    ¬IsSquare a := by sorry
