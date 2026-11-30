-- Prove2me | Theorems.hex_77.hex_1e.Thm_D1Bound5_smallPairMask_1_1_14_valid
-- name    : D1Bound5.smallPairMask_1_1_14_valid
-- status  : Proved
-- author  : @tp
-- created : 2026-10-24T01:34:55.701058+00:00
-- url     : https://prove2.me/theorems/771ebc78-30c1-4a62-a97e-4a07de027ace
-- title:
--   Validity of coordinate square mask smallPairMask_1_1_14
-- statement:
--   The mask `smallPairMask_1_1_14` accepts every square modulo 47 in the quadratic coordinate algebra with relation ω² = τω − ν, where τ = 1 and ν = 1. This includes the zero square.
-- source:
--   D1Bound5/SmallPairSieve_1_1.lean, lines 78-80, SHA-256 1d8f95bc4892e90bd05d01e91bc00986257d3ff7687a0c2cb9996f150d2f1c65. Project: https://github.com/tomislav-math/d1-bound5-lean

import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Data.Int.Sqrt
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Definitions.hex_17.hex_e2.Def_D1Bound5_FastSquareTest_Definitions
import Definitions.hex_c9.hex_c3.Def_D1Bound5_SmallPairSieve_1_1_Definitions

section
namespace D1Bound5
set_option maxRecDepth 100000
set_option maxHeartbeats 0












































theorem _root_.D1Bound5.smallPairMask_1_1_14_valid : CoordinateSquareMaskValid 1 1 46 smallPairMask_1_1_14 := by sorry



































end D1Bound5
end
