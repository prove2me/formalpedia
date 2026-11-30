-- Prove2me | Theorems.hex_ae.hex_86.Thm_D1Bound5_smallDisk_1_2_eq
-- name    : D1Bound5.smallDisk_1_2_eq
-- status  : Proved
-- author  : @tp
-- created : 2026-10-24T00:20:45.033363+00:00
-- url     : https://prove2.me/theorems/ae86e99e-4d41-41f7-8d47-0aa507769cf0
-- title:
--   Small Disk 1 2 eq
-- statement:
--   Auxiliary result `smallDisk_1_2_eq` in the proof of the bound five for Diophantine D(1) sets in imaginary quadratic integer rings. The formal statement specifies its hypotheses and conclusion; a mathematical prose description remains to be supplied.
-- source:
--   D1Bound5/SmallQuadrupleData.lean, lines 146-147, SHA-256 83944223ca113d2d1cc1c359d4a5cef8fb9f895b6e7bf9288b74b8f7a03d8908. Project: https://github.com/tomislav-math/d1-bound5-lean

import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Algebra.Ring.Basic
import Mathlib.Algebra.Ring.Equiv
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Int.Interval
import Mathlib.Data.Int.Sqrt
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Definitions.hex_ae.hex_c7.Def_D1Bound5_Coordinates_Definitions
import Definitions.hex_9d.hex_7d.Def_D1Bound5_DiskEnumeration_Definitions
import Definitions.hex_b8.hex_32.Def_D1Bound5_SmallQuadrupleData_Definitions

section
namespace D1Bound5
open QuadInt
set_option maxRecDepth 32768
set_option maxHeartbeats 6000000











































































theorem _root_.D1Bound5.smallDisk_1_2_eq : disk 1 2 8 = smallDisk_1_2.toFinset := by sorry























































end D1Bound5
end
