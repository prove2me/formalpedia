-- Prove2me | Theorems.hex_a5.hex_b7.Thm_D1Bound5_smallPairMask_1_4_9_valid
-- name    : D1Bound5.smallPairMask_1_4_9_valid
-- status  : Proved
-- author  : @tp
-- created : 2026-10-24T01:37:37.747987+00:00
-- url     : https://prove2.me/theorems/a5b7d85c-3560-4d4a-a491-5639166e51f3
-- title:
--   Validity of coordinate square mask smallPairMask_1_4_9
-- statement:
--   The mask `smallPairMask_1_4_9` accepts every square modulo 29 in the quadratic coordinate algebra with relation ω² = τω − ν, where τ = 1 and ν = 4. This includes the zero square.
-- source:
--   D1Bound5/SmallPairSieve_1_4.lean, lines 53-55, SHA-256 288ffe9f02afbba2c795f7e67434735805e85f62160458afe593f90ec72631e5. Project: https://github.com/tomislav-math/d1-bound5-lean

import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Data.Int.Sqrt
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Definitions.hex_17.hex_e2.Def_D1Bound5_FastSquareTest_Definitions
import Definitions.hex_11.hex_29.Def_D1Bound5_SmallPairSieve_1_4_Definitions

section
namespace D1Bound5
set_option maxRecDepth 100000
set_option maxHeartbeats 0





























theorem _root_.D1Bound5.smallPairMask_1_4_9_valid : CoordinateSquareMaskValid 1 4 28 smallPairMask_1_4_9 := by sorry


















































end D1Bound5
end
