-- Prove2me | Theorems.hex_51.hex_8d.Thm_D1Bound5_smallTriples_1_1_checked
-- name    : D1Bound5.smallTriples_1_1_checked
-- status  : Proved
-- author  : @tp
-- created : 2026-10-24T00:48:55.490993+00:00
-- url     : https://prove2.me/theorems/518d51c6-3b93-4cb4-92fa-7dcfafd36177
-- title:
--   Small Triples 1 1 checked
-- statement:
--   Auxiliary result `smallTriples_1_1_checked` in the proof of the bound five for Diophantine D(1) sets in imaginary quadratic integer rings. The formal statement specifies its hypotheses and conclusion; a mathematical prose description remains to be supplied.
-- source:
--   D1Bound5/SmallTripleData.lean, lines 217-219, SHA-256 d79644481c842f2a40b2f5554666f54fa185f12915c38d31e4f1b24ec16844da. Project: https://github.com/tomislav-math/d1-bound5-lean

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
import Definitions.hex_b8.hex_32.Def_D1Bound5_SmallQuadrupleData_Definitions
import Definitions.hex_af.hex_20.Def_D1Bound5_SmallTripleCheck_Definitions
import Definitions.hex_36.hex_bc.Def_D1Bound5_SmallTripleData_Definitions

section
namespace D1Bound5
open QuadInt
set_option maxRecDepth 32768
set_option maxHeartbeats 6000000


























































theorem _root_.D1Bound5.smallTriples_1_1_checked :
    smallTripleClassifiedBool smallDisk_1_1 (smallTripleTable 1 1) = true := by sorry

































end D1Bound5
end
