-- Prove2me | Theorems.hex_56.hex_2e.Thm_D1Bound5_smallPairMask_0_1_5_valid
-- name    : D1Bound5.smallPairMask_0_1_5_valid
-- status  : Proved
-- author  : @tp
-- created : 2026-10-24T01:37:26.206409+00:00
-- url     : https://prove2.me/theorems/562ef46a-3b94-4aee-8140-7f8c20bb3b7b
-- title:
--   Validity of coordinate square mask smallPairMask_0_1_5
-- statement:
--   The mask `smallPairMask_0_1_5` accepts every square modulo 13 in the quadratic coordinate algebra with relation ω² = τω − ν, where τ = 0 and ν = 1. This includes the zero square.
-- source:
--   D1Bound5/SmallPairSieve_0_1.lean, lines 33-35, SHA-256 eaf1d5f5326c4a56c61103de3d113bacbce9b50a1751561fda279bb01be33134. Project: https://github.com/tomislav-math/d1-bound5-lean

import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Data.Int.Sqrt
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Definitions.hex_17.hex_e2.Def_D1Bound5_FastSquareTest_Definitions
import Definitions.hex_32.hex_6f.Def_D1Bound5_SmallPairSieve_0_1_Definitions

section
namespace D1Bound5
set_option maxRecDepth 100000
set_option maxHeartbeats 0

















theorem _root_.D1Bound5.smallPairMask_0_1_5_valid : CoordinateSquareMaskValid 0 1 12 smallPairMask_0_1_5 := by sorry






























































end D1Bound5
end
