-- Prove2me | Theorems.hex_be.hex_a5.Thm_D1Bound5_oneSmallDisk_300_1_5_eq
-- name    : D1Bound5.oneSmallDisk_300_1_5_eq
-- status  : Proved
-- author  : @tp
-- created : 2026-10-24T00:40:57.19802+00:00
-- url     : https://prove2.me/theorems/bea53d1b-0e60-4f27-bab4-def5ca7894ff
-- title:
--   One Small Disk 300 1 5 eq
-- statement:
--   Auxiliary result `oneSmallDisk_300_1_5_eq` in the proof of the bound five for Diophantine D(1) sets in imaginary quadratic integer rings. The formal statement specifies its hypotheses and conclusion; a mathematical prose description remains to be supplied.
-- source:
--   D1Bound5/OneSmallDisks.lean, lines 10067-10069, SHA-256 d3631e558f24a2c5d5c5bf3094b0a66f9d4e156f88e613285548da0e0753f985. Project: https://github.com/tomislav-math/d1-bound5-lean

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
import Definitions.hex_ae.hex_c7.Def_D1Bound5_Coordinates_Definitions
import Definitions.hex_9d.hex_7d.Def_D1Bound5_DiskEnumeration_Definitions
import Definitions.hex_1e.hex_0c.Def_D1Bound5_OneSmallDisks_Definitions

section
namespace D1Bound5
open QuadInt
set_option maxRecDepth 32768
set_option maxHeartbeats 12000000







































































theorem _root_.D1Bound5.oneSmallDisk_300_1_5_eq : disk 1 5 300 = oneSmallDisk_300_1_5.toFinset := by sorry









end D1Bound5
end
