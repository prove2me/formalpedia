-- Prove2me | Theorems.hex_a4.hex_89.Thm_D1Bound5_oneSmallThirds_30_complete
-- name    : D1Bound5.oneSmallThirds_30_complete
-- status  : Proved
-- author  : @tp
-- created : 2026-10-24T00:26:13.479414+00:00
-- url     : https://prove2.me/theorems/a4895746-fd77-44ef-a419-d3e43f72a8e0
-- title:
--   One Small Thirds 30 complete
-- statement:
--   Auxiliary result `oneSmallThirds_30_complete` in the proof of the bound five for Diophantine D(1) sets in imaginary quadratic integer rings. The formal statement specifies its hypotheses and conclusion; a mathematical prose description remains to be supplied.
-- source:
--   D1Bound5/OneSmallThirdData.lean, lines 527-533, SHA-256 1a99812615576213a57446af3223d15f39986fed5a03e5b58ab6c3210a77a7c2. Project: https://github.com/tomislav-math/d1-bound5-lean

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
import Definitions.hex_2c.hex_cc.Def_D1Bound5_OneSmallThirdData_Definitions_002
import Definitions.hex_80.hex_b8.Def_D1Bound5_PairExtensionCore_Definitions

section
namespace D1Bound5
open QuadInt
set_option maxRecDepth 32768
set_option maxHeartbeats 12000000























































































































































































































































theorem _root_.D1Bound5.oneSmallThirds_30_complete (s : QuadInt 1 2) (hbound : s.norm ≤ 224)
    (horder : oneSmallPairB_30.norm ≤ s.norm)
    (ha : s ≠ oneSmallPairA_30) (hb : s ≠ oneSmallPairB_30)
    (hpair : PairExtension oneSmallPairA_30 oneSmallPairB_30 s) : s ∈ oneSmallThirds_30 := by sorry









































































end D1Bound5
end
