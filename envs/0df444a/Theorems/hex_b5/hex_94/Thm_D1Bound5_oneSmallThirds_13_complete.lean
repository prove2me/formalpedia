-- Prove2me | Theorems.hex_b5.hex_94.Thm_D1Bound5_oneSmallThirds_13_complete
-- name    : D1Bound5.oneSmallThirds_13_complete
-- status  : Proved
-- author  : @tp
-- created : 2026-10-23T23:48:04.419337+00:00
-- url     : https://prove2.me/theorems/b594c390-48e7-41af-8083-ced8b97e0d9c
-- title:
--   One Small Thirds 13 complete
-- statement:
--   Auxiliary result `oneSmallThirds_13_complete` in the proof of the bound five for Diophantine D(1) sets in imaginary quadratic integer rings. The formal statement specifies its hypotheses and conclusion; a mathematical prose description remains to be supplied.
-- source:
--   D1Bound5/OneSmallThirdData.lean, lines 238-244, SHA-256 1a99812615576213a57446af3223d15f39986fed5a03e5b58ab6c3210a77a7c2. Project: https://github.com/tomislav-math/d1-bound5-lean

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
import Definitions.hex_94.hex_77.Def_D1Bound5_OneSmallThirdData_Definitions_001
import Definitions.hex_80.hex_b8.Def_D1Bound5_PairExtensionCore_Definitions

section
namespace D1Bound5
open QuadInt
set_option maxRecDepth 32768
set_option maxHeartbeats 12000000















































































































theorem _root_.D1Bound5.oneSmallThirds_13_complete (s : QuadInt 1 1) (hbound : s.norm ≤ 224)
    (horder : oneSmallPairB_13.norm ≤ s.norm)
    (ha : s ≠ oneSmallPairA_13) (hb : s ≠ oneSmallPairB_13)
    (hpair : PairExtension oneSmallPairA_13 oneSmallPairB_13 s) : s ∈ oneSmallThirds_13 := by sorry

















































































































































































































end D1Bound5
end
