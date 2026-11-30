-- Prove2me | Theorems.hex_d4.hex_3d.Thm_D1Bound5_oneSmallFourth_0_growth
-- name    : D1Bound5.oneSmallFourth_0_growth
-- status  : Proved
-- author  : @tp
-- created : 2026-10-24T00:04:35.932906+00:00
-- url     : https://prove2.me/theorems/d43d689f-998a-4a07-b838-509683e8a8a3
-- title:
--   Fourth-element norm bound for case 0
-- statement:
--   For the specified anchors a, b and s, every element z below the stated norm cutoff for which az + 1, bz + 1 and sz + 1 are squares satisfies N(z) ≤ 4N(b)N(s).
-- source:
--   D1Bound5/OneSmallFourthData1.lean, lines 16-26, SHA-256 fbe5d4af355a60f4a8c89a4d8ea6491dec3a75d17233e2ab145f623df38cf125. Project: https://github.com/tomislav-math/d1-bound5-lean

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
import Definitions.hex_7a.hex_5f.Def_D1Bound5_OneSmallFourthData1_Definitions
import Definitions.hex_94.hex_77.Def_D1Bound5_OneSmallThirdData_Definitions_001

section
namespace D1Bound5
open QuadInt
set_option maxRecDepth 32768
set_option maxHeartbeats 12000000






theorem _root_.D1Bound5.oneSmallFourth_0_growth (z : QuadInt 0 1)
    (hz : z.norm < oneSmallTripleCutoff_0)
    (ha : ∃ q, q*q = oneSmallPairA_0*z+1)
    (hb : ∃ q, q*q = oneSmallPairB_0*z+1)
    (hs : ∃ q, q*q = oneSmallTripleS_0*z+1) :
    z.norm ≤ 4*oneSmallPairB_0.norm*oneSmallTripleS_0.norm := by sorry


















































end D1Bound5
end
