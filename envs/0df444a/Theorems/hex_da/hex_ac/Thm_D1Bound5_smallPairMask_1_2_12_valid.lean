-- Prove2me | Theorems.hex_da.hex_ac.Thm_D1Bound5_smallPairMask_1_2_12_valid
-- name    : D1Bound5.smallPairMask_1_2_12_valid
-- status  : Proved
-- author  : @tp
-- created : 2026-10-24T01:36:34.032845+00:00
-- url     : https://prove2.me/theorems/daac677c-2c6c-4ad6-8006-71b371753375
-- title:
--   Validity of coordinate square mask smallPairMask_1_2_12
-- statement:
--   The mask `smallPairMask_1_2_12` accepts every square modulo 41 in the quadratic coordinate algebra with relation ω² = τω − ν, where τ = 1 and ν = 2. This includes the zero square.
-- source:
--   D1Bound5/SmallPairSieve_1_2.lean, lines 68-70, SHA-256 0e06eb108afce10f63dd87b8402973d477820e1a7d76cfa29f8e0be3d77d5235. Project: https://github.com/tomislav-math/d1-bound5-lean

import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Data.Int.Sqrt
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Definitions.hex_17.hex_e2.Def_D1Bound5_FastSquareTest_Definitions
import Definitions.hex_7b.hex_e7.Def_D1Bound5_SmallPairSieve_1_2_Definitions

section
namespace D1Bound5
set_option maxRecDepth 100000
set_option maxHeartbeats 0






































theorem _root_.D1Bound5.smallPairMask_1_2_12_valid : CoordinateSquareMaskValid 1 2 40 smallPairMask_1_2_12 := by sorry









































end D1Bound5
end
