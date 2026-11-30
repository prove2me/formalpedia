-- Prove2me | Theorems.hex_a6.hex_af.Thm_D1Bound5_firstPairGeometryRow_34_has_fixed_row
-- name    : D1Bound5.firstPairGeometryRow_34_has_fixed_row
-- status  : Proved
-- author  : @tp
-- created : 2026-10-23T23:38:38.536975+00:00
-- url     : https://prove2.me/theorems/a6af1686-91dd-4233-9e46-ddd45d3dba9e
-- title:
--   First Pair Geometry Row 34 has fixed row
-- statement:
--   Auxiliary result `firstPairGeometryRow_34_has_fixed_row` in the proof of the bound five for Diophantine D(1) sets in imaginary quadratic integer rings. The formal statement specifies its hypotheses and conclusion; a mathematical prose description remains to be supplied.
-- source:
--   D1Bound5/FirstPairGeometryFixedRows.lean, lines 224-228, SHA-256 84225093eb3f30b90e3cc61b11e72d39cd0cb1bab3442a3d330db9c6b02d9f97. Project: https://github.com/tomislav-math/d1-bound5-lean

import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Algebra.Ring.Basic
import Mathlib.Algebra.Ring.Equiv
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Int.Interval
import Mathlib.Data.Int.Sqrt
import Mathlib.Data.List.Range
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Definitions.hex_d6.hex_92.Def_D1Bound5_FirstPairGeometryData_Definitions_001
import Definitions.hex_65.hex_73.Def_D1Bound5_FirstPairGeometryFixedRows_Definitions
import Definitions.hex_89.hex_00.Def_D1Bound5_OneSmallCutoffArithmetic_Definitions_001
import Definitions.hex_2b.hex_58.Def_D1Bound5_OneSmallCutoffArithmetic_Definitions_002

section
namespace D1Bound5





set_option maxRecDepth 100000
set_option maxHeartbeats 0





































































theorem _root_.D1Bound5.firstPairGeometryRow_34_has_fixed_row :
    ∃ r ∈ oneSmallCutoffRows, FirstPairGeometryMatches firstPairGeometryRow_34 r := by sorry















end D1Bound5
end
