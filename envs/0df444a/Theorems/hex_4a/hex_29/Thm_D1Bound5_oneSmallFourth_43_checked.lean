-- Prove2me | Theorems.hex_4a.hex_29.Thm_D1Bound5_oneSmallFourth_43_checked
-- name    : D1Bound5.oneSmallFourth_43_checked
-- status  : Proved
-- author  : @tp
-- created : 2026-10-24T00:41:44.891833+00:00
-- url     : https://prove2.me/theorems/4a296cb3-f6b7-4e89-b8f5-5b695413af25
-- title:
--   Finite fourth-element growth certificate
-- statement:
--   The finite fourth-element growth check succeeds for anchors `oneSmallPairA_31`, `oneSmallPairB_31`, `oneSmallTripleS_43`, cutoff `oneSmallTripleCutoff_43`, and root list `oneSmallDisk_300_1_3`. Every tested candidate below this cutoff that passes the three square conditions satisfies N(z) ≤ 4N(b)N(s).
-- source:
--   D1Bound5/OneSmallFourthData6.lean, lines 71-74, SHA-256 7aac959f93eca3ae2cb1239543f66f1845a1dfb068e2493999adf9be5e60d0a6. Project: https://github.com/tomislav-math/d1-bound5-lean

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
import Definitions.hex_1e.hex_0c.Def_D1Bound5_OneSmallDisks_Definitions
import Definitions.hex_49.hex_02.Def_D1Bound5_OneSmallFiniteCheck_Definitions
import Definitions.hex_c2.hex_15.Def_D1Bound5_OneSmallFourthData6_Definitions
import Definitions.hex_2c.hex_cc.Def_D1Bound5_OneSmallThirdData_Definitions_002

section
namespace D1Bound5
open QuadInt
set_option maxRecDepth 32768
set_option maxHeartbeats 12000000

























theorem _root_.D1Bound5.oneSmallFourth_43_checked :
    oneSmallFourthGrowthBool oneSmallPairA_31 oneSmallPairB_31 oneSmallTripleS_43
      oneSmallTripleCutoff_43 oneSmallDisk_300_1_3 = true := by sorry































end D1Bound5
end
