-- Prove2me | Theorems.hex_9c.hex_bb.Thm_D1Bound5_smallPairMask_0_2_22_valid
-- name    : D1Bound5.smallPairMask_0_2_22_valid
-- status  : Proved
-- author  : @tp
-- created : 2026-10-24T01:36:27.809984+00:00
-- url     : https://prove2.me/theorems/9cbbf8a3-6620-407d-843f-8c0c9249a294
-- title:
--   Validity of coordinate square mask smallPairMask_0_2_22
-- statement:
--   The mask `smallPairMask_0_2_22` accepts every square modulo 83 in the quadratic coordinate algebra with relation ω² = τω − ν, where τ = 0 and ν = 2. This includes the zero square.
-- source:
--   D1Bound5/SmallPairSieve_0_2.lean, lines 118-120, SHA-256 727515d7ea212c81f61f9fffb0286c4230effd65a8b39446d16d452557af244b. Project: https://github.com/tomislav-math/d1-bound5-lean

import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Data.Int.Sqrt
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Definitions.hex_17.hex_e2.Def_D1Bound5_FastSquareTest_Definitions
import Definitions.hex_46.hex_9c.Def_D1Bound5_SmallPairSieve_0_2_Definitions

section
namespace D1Bound5
set_option maxRecDepth 100000
set_option maxHeartbeats 0




































































theorem _root_.D1Bound5.smallPairMask_0_2_22_valid : CoordinateSquareMaskValid 0 2 82 smallPairMask_0_2_22 := by sorry











end D1Bound5
end
