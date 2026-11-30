-- Prove2me | Theorems.hex_c6.hex_53.Thm_D1Bound5_smallPairMask_0_6_3_valid
-- name    : D1Bound5.smallPairMask_0_6_3_valid
-- status  : Proved
-- author  : @tp
-- created : 2026-10-24T01:35:34.284112+00:00
-- url     : https://prove2.me/theorems/c653134e-27fb-4251-b500-5fe6d27202aa
-- title:
--   Validity of coordinate square mask smallPairMask_0_6_3
-- statement:
--   The mask `smallPairMask_0_6_3` accepts every square modulo 7 in the quadratic coordinate algebra with relation ω² = τω − ν, where τ = 0 and ν = 6. This includes the zero square.
-- source:
--   D1Bound5/SmallPairSieve_0_6.lean, lines 23-25, SHA-256 039d6ed0595df155d20a4352a6e96fcb683b909e3c29c990bf40514bd1a3371d. Project: https://github.com/tomislav-math/d1-bound5-lean

import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Data.Int.Sqrt
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Definitions.hex_17.hex_e2.Def_D1Bound5_FastSquareTest_Definitions
import Definitions.hex_b4.hex_42.Def_D1Bound5_SmallPairSieve_0_6_Definitions

section
namespace D1Bound5
set_option maxRecDepth 100000
set_option maxHeartbeats 0











theorem _root_.D1Bound5.smallPairMask_0_6_3_valid : CoordinateSquareMaskValid 0 6 6 smallPairMask_0_6_3 := by sorry




































































end D1Bound5
end
