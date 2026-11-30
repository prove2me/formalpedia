-- Prove2me | Theorems.hex_d9.hex_fd.Thm_D1Bound5_firstPairGeometryRowsAt_covers_1_6
-- name    : D1Bound5.firstPairGeometryRowsAt_covers_1_6
-- status  : Proved
-- author  : @tp
-- created : 2026-10-23T23:23:45.750357+00:00
-- url     : https://prove2.me/theorems/d9fd66d6-029c-4581-a6b1-b60f62186e8a
-- title:
--   First Pair Geometry Rows At covers 1 6
-- statement:
--   Auxiliary result `firstPairGeometryRowsAt_covers_1_6` in the proof of the bound five for Diophantine D(1) sets in imaginary quadratic integer rings. The formal statement specifies its hypotheses and conclusion; a mathematical prose description remains to be supplied.
-- source:
--   D1Bound5/FirstPairGeometryData.lean, lines 433-435, SHA-256 ca79ea3d5261caa9f78a67579ed8bf7ee86ad2bdfe411217ba297b1a793cea9a. Project: https://github.com/tomislav-math/d1-bound5-lean

import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Algebra.Ring.Basic
import Mathlib.Algebra.Ring.Equiv
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Int.Interval
import Mathlib.Data.Int.Sqrt
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Definitions.hex_ae.hex_c7.Def_D1Bound5_Coordinates_Definitions
import Definitions.hex_b2.hex_1a.Def_D1Bound5_FirstPairData_Definitions
import Definitions.hex_c1.hex_8f.Def_D1Bound5_FirstPairGeometryData_Definitions_002

section
namespace D1Bound5
open QuadInt



namespace FirstPairGeometryRow






























end FirstPairGeometryRow

set_option maxHeartbeats 0
set_option maxRecDepth 100000





























































































































































































theorem _root_.D1Bound5.firstPairGeometryRowsAt_covers_1_6 :
    firstPairRepresentatives_1_6 ⊆ (firstPairGeometryRowsAt 1 6).toFinset := by sorry

end D1Bound5
end
