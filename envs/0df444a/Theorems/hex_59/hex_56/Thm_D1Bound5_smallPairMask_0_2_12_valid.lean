-- Prove2me | Theorems.hex_59.hex_56.Thm_D1Bound5_smallPairMask_0_2_12_valid
-- name    : D1Bound5.smallPairMask_0_2_12_valid
-- status  : Proved
-- author  : @tp
-- created : 2026-10-24T01:37:37.108097+00:00
-- url     : https://prove2.me/theorems/59568707-9c73-47cf-ae10-21c244ae3d6d
-- title:
--   Validity of coordinate square mask smallPairMask_0_2_12
-- statement:
--   The mask `smallPairMask_0_2_12` accepts every square modulo 41 in the quadratic coordinate algebra with relation ω² = τω − ν, where τ = 0 and ν = 2. This includes the zero square.
-- source:
--   D1Bound5/SmallPairSieve_0_2.lean, lines 68-70, SHA-256 727515d7ea212c81f61f9fffb0286c4230effd65a8b39446d16d452557af244b. Project: https://github.com/tomislav-math/d1-bound5-lean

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






































theorem _root_.D1Bound5.smallPairMask_0_2_12_valid : CoordinateSquareMaskValid 0 2 40 smallPairMask_0_2_12 := by sorry









































end D1Bound5
end
