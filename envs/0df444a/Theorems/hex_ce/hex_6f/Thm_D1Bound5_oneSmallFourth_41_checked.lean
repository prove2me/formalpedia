-- Prove2me | Theorems.hex_ce.hex_6f.Thm_D1Bound5_oneSmallFourth_41_checked
-- name    : D1Bound5.oneSmallFourth_41_checked
-- status  : Proved
-- author  : @tp
-- created : 2026-10-24T00:41:10.641611+00:00
-- url     : https://prove2.me/theorems/ce6f1884-22a5-4f53-8641-6a63f7531580
-- title:
--   Finite fourth-element growth certificate
-- statement:
--   The finite fourth-element growth check succeeds for anchors `oneSmallPairA_30`, `oneSmallPairB_30`, `oneSmallTripleS_41`, cutoff `oneSmallTripleCutoff_41`, and root list `oneSmallDisk_300_1_2`. Every tested candidate below this cutoff that passes the three square conditions satisfies N(z) ≤ 4N(b)N(s).
-- source:
--   D1Bound5/OneSmallFourthData6.lean, lines 31-34, SHA-256 7aac959f93eca3ae2cb1239543f66f1845a1dfb068e2493999adf9be5e60d0a6. Project: https://github.com/tomislav-math/d1-bound5-lean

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











theorem _root_.D1Bound5.oneSmallFourth_41_checked :
    oneSmallFourthGrowthBool oneSmallPairA_30 oneSmallPairB_30 oneSmallTripleS_41
      oneSmallTripleCutoff_41 oneSmallDisk_300_1_2 = true := by sorry













































end D1Bound5
end
