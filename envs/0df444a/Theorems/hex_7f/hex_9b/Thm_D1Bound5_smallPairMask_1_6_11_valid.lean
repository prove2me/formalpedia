-- Prove2me | Theorems.hex_7f.hex_9b.Thm_D1Bound5_smallPairMask_1_6_11_valid
-- name    : D1Bound5.smallPairMask_1_6_11_valid
-- status  : Proved
-- author  : @tp
-- created : 2026-10-24T01:32:41.235777+00:00
-- url     : https://prove2.me/theorems/7f9bdc5e-be60-4900-8c70-9c2bd840607d
-- title:
--   Validity of coordinate square mask smallPairMask_1_6_11
-- statement:
--   The mask `smallPairMask_1_6_11` accepts every square modulo 37 in the quadratic coordinate algebra with relation ω² = τω − ν, where τ = 1 and ν = 6. This includes the zero square.
-- source:
--   D1Bound5/SmallPairSieve_1_6.lean, lines 63-65, SHA-256 a0d4837d188b69add6b5ce02fdb6e201af10251d67a713e6326c08a226549d2d. Project: https://github.com/tomislav-math/d1-bound5-lean

import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Data.Int.Sqrt
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Definitions.hex_17.hex_e2.Def_D1Bound5_FastSquareTest_Definitions
import Definitions.hex_64.hex_17.Def_D1Bound5_SmallPairSieve_1_6_Definitions

section
namespace D1Bound5
set_option maxRecDepth 100000
set_option maxHeartbeats 0



































theorem _root_.D1Bound5.smallPairMask_1_6_11_valid : CoordinateSquareMaskValid 1 6 36 smallPairMask_1_6_11 := by sorry












































end D1Bound5
end
