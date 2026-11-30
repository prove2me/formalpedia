-- Prove2me | Theorems.hex_af.hex_a7.Thm_D1Bound5_oneSmallFourth_17_growth
-- name    : D1Bound5.oneSmallFourth_17_growth
-- status  : Proved
-- author  : @tp
-- created : 2026-10-23T23:58:13.085361+00:00
-- url     : https://prove2.me/theorems/afa769fc-94fe-45e8-8794-10808cbba214
-- title:
--   Fourth-element norm bound for case 17
-- statement:
--   For the specified anchors a, b and s, every element z below the stated norm cutoff for which az + 1, bz + 1 and sz + 1 are squares satisfies N(z) ≤ 4N(b)N(s).
-- source:
--   D1Bound5/OneSmallFourthData3.lean, lines 36-46, SHA-256 712ce9ac0d1d7ce039679eee84a0208d19beae02c5a7354f5a8d0215830eb273. Project: https://github.com/tomislav-math/d1-bound5-lean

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
import Definitions.hex_72.hex_35.Def_D1Bound5_OneSmallFourthData3_Definitions
import Definitions.hex_94.hex_77.Def_D1Bound5_OneSmallThirdData_Definitions_001

section
namespace D1Bound5
open QuadInt
set_option maxRecDepth 32768
set_option maxHeartbeats 12000000













theorem _root_.D1Bound5.oneSmallFourth_17_growth (z : QuadInt 1 1)
    (hz : z.norm < oneSmallTripleCutoff_17)
    (ha : ∃ q, q*q = oneSmallPairA_12*z+1)
    (hb : ∃ q, q*q = oneSmallPairB_12*z+1)
    (hs : ∃ q, q*q = oneSmallTripleS_17*z+1) :
    z.norm ≤ 4*oneSmallPairB_12.norm*oneSmallTripleS_17.norm := by sorry











































end D1Bound5
end
