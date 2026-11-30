-- Prove2me | Theorems.hex_58.hex_74.Thm_D1Bound5_firstPair_1_1_checked
-- name    : D1Bound5.firstPair_1_1_checked
-- status  : Proved
-- author  : @tp
-- created : 2026-10-23T23:53:52.713141+00:00
-- url     : https://prove2.me/theorems/587480b2-04de-432e-bb88-0fddb649ea65
-- title:
--   First Pair 1 1 checked
-- statement:
--   Auxiliary result `firstPair_1_1_checked` in the proof of the bound five for Diophantine D(1) sets in imaginary quadratic integer rings. The formal statement specifies its hypotheses and conclusion; a mathematical prose description remains to be supplied.
-- source:
--   D1Bound5/FirstPairData.lean, lines 239-241, SHA-256 7313a343cb5732f1d2357b582d7fff94832a88101669f0b066de7d6ee8e698a5. Project: https://github.com/tomislav-math/d1-bound5-lean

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
import Definitions.hex_49.hex_02.Def_D1Bound5_OneSmallFiniteCheck_Definitions
import Definitions.hex_b8.hex_32.Def_D1Bound5_SmallQuadrupleData_Definitions

section
namespace D1Bound5
open QuadInt
set_option maxRecDepth 32768
set_option maxHeartbeats 12000000













































































































theorem _root_.D1Bound5.firstPair_1_1_checked :
    firstPairClassifiedBool smallDisk_1_1 smallDisk_1_1 (firstPairTable 1 1) = true := by sorry

































end D1Bound5
end
