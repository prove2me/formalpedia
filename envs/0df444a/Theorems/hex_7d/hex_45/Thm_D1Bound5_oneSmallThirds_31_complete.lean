-- Prove2me | Theorems.hex_7d.hex_45.Thm_D1Bound5_oneSmallThirds_31_complete
-- name    : D1Bound5.oneSmallThirds_31_complete
-- status  : Proved
-- author  : @tp
-- created : 2026-10-23T23:50:13.801853+00:00
-- url     : https://prove2.me/theorems/7d45a45f-f96d-4808-97a1-51777e6bdd9f
-- title:
--   One Small Thirds 31 complete
-- statement:
--   Auxiliary result `oneSmallThirds_31_complete` in the proof of the bound five for Diophantine D(1) sets in imaginary quadratic integer rings. The formal statement specifies its hypotheses and conclusion; a mathematical prose description remains to be supplied.
-- source:
--   D1Bound5/OneSmallThirdData.lean, lines 544-550, SHA-256 1a99812615576213a57446af3223d15f39986fed5a03e5b58ab6c3210a77a7c2. Project: https://github.com/tomislav-math/d1-bound5-lean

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































































































































































































































































theorem _root_.D1Bound5.oneSmallThirds_31_complete (s : QuadInt 1 3) (hbound : s.norm ≤ 224)
    (horder : oneSmallPairB_31.norm ≤ s.norm)
    (ha : s ≠ oneSmallPairA_31) (hb : s ≠ oneSmallPairB_31)
    (hpair : PairExtension oneSmallPairA_31 oneSmallPairB_31 s) : s ∈ oneSmallThirds_31 := by sorry

































































end D1Bound5
end
