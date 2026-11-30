-- Prove2me | Theorems.hex_80.hex_22.Thm_D1Bound5_smallPairMask_1_1_20_valid
-- name    : D1Bound5.smallPairMask_1_1_20_valid
-- status  : Proved
-- author  : @tp
-- created : 2026-10-24T01:35:29.27728+00:00
-- url     : https://prove2.me/theorems/8022f770-fb31-4678-8a44-55ecf8c7f228
-- title:
--   Validity of coordinate square mask smallPairMask_1_1_20
-- statement:
--   The mask `smallPairMask_1_1_20` accepts every square modulo 73 in the quadratic coordinate algebra with relation ω² = τω − ν, where τ = 1 and ν = 1. This includes the zero square.
-- source:
--   D1Bound5/SmallPairSieve_1_1.lean, lines 108-110, SHA-256 1d8f95bc4892e90bd05d01e91bc00986257d3ff7687a0c2cb9996f150d2f1c65. Project: https://github.com/tomislav-math/d1-bound5-lean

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






























































theorem _root_.D1Bound5.smallPairMask_1_1_20_valid : CoordinateSquareMaskValid 1 1 72 smallPairMask_1_1_20 := by sorry

















end D1Bound5
end
