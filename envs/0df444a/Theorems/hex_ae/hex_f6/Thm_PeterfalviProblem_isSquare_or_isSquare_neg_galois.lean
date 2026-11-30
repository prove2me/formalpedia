-- Prove2me | Theorems.hex_ae.hex_f6.Thm_PeterfalviProblem_isSquare_or_isSquare_neg_galois
-- name    : PeterfalviProblem.isSquare_or_isSquare_neg_galois
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T07:30:37.966746+00:00
-- url     : https://prove2.me/theorems/aef6a6df-f351-4497-b0f9-90ff700aefd3
-- title:
--   Peterfalvi Problem: is Square or is Square neg galois
-- statement:
--   In `𝔽_{3^q}` with `q` odd, every nonzero element is a square or minus a square.
--
--   Source: https://github.com/yawara/peterfalvi-problem/blob/698b7ae0af649f7fad48c482aa8ff0d2d14336bb/PeterfalviProblem/Basic/NormOneUnits.lean#L171-L178
-- source:
--   https://github.com/yawara/peterfalvi-problem/blob/698b7ae0af649f7fad48c482aa8ff0d2d14336bb/PeterfalviProblem/Basic/NormOneUnits.lean#L171-L178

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

theorem PeterfalviProblem.isSquare_or_isSquare_neg_galois [Fact p.Prime] (hp : p = 3) (hq0 : q ≠ 0)
    (hqodd : Odd q) {a : GaloisField p q} (ha : a ≠ 0) : IsSquare a ∨ IsSquare (-a) := by sorry
