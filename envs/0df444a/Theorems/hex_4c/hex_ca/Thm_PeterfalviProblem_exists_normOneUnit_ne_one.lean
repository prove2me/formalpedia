-- Prove2me | Theorems.hex_4c.hex_ca.Thm_PeterfalviProblem_exists_normOneUnit_ne_one
-- name    : PeterfalviProblem.exists_normOneUnit_ne_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T07:33:19.715998+00:00
-- url     : https://prove2.me/theorems/4cca5075-22ac-4495-8a8c-b826aecfc35b
-- title:
--   Peterfalvi Problem: exists norm One Unit ne one
-- statement:
--   There is a norm-one unit other than `1`, provided `q > 1`.
--
--   Source: https://github.com/yawara/peterfalvi-problem/blob/698b7ae0af649f7fad48c482aa8ff0d2d14336bb/PeterfalviProblem/Basic/NormOneUnits.lean#L117-L121
-- source:
--   https://github.com/yawara/peterfalvi-problem/blob/698b7ae0af649f7fad48c482aa8ff0d2d14336bb/PeterfalviProblem/Basic/NormOneUnits.lean#L117-L121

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

theorem PeterfalviProblem.exists_normOneUnit_ne_one [Fact p.Prime] (hq : 1 < q) :
    ∃ u : normOneUnits p q, u ≠ 1 := by sorry
