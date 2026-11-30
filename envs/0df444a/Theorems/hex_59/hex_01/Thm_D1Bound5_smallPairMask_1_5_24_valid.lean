-- Prove2me | Theorems.hex_59.hex_01.Thm_D1Bound5_smallPairMask_1_5_24_valid
-- name    : D1Bound5.smallPairMask_1_5_24_valid
-- status  : Proved
-- author  : @tp
-- created : 2026-10-24T01:36:38.25849+00:00
-- url     : https://prove2.me/theorems/5901922a-eb1c-461c-8f91-212851d54921
-- title:
--   Validity of coordinate square mask smallPairMask_1_5_24
-- statement:
--   The mask `smallPairMask_1_5_24` accepts every square modulo 97 in the quadratic coordinate algebra with relation ω² = τω − ν, where τ = 1 and ν = 5. This includes the zero square.
-- source:
--   D1Bound5/SmallPairSieve_1_5.lean, lines 128-130, SHA-256 c3b18f5f92d3bd3049e97d354d5517844eb8013847c09db6dcd9e0cf4f226890. Project: https://github.com/tomislav-math/d1-bound5-lean

import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Data.Int.Sqrt
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Definitions.hex_17.hex_e2.Def_D1Bound5_FastSquareTest_Definitions
import Definitions.hex_a8.hex_ab.Def_D1Bound5_SmallPairSieve_1_5_Definitions

section
namespace D1Bound5
set_option maxRecDepth 100000
set_option maxHeartbeats 0










































































theorem _root_.D1Bound5.smallPairMask_1_5_24_valid : CoordinateSquareMaskValid 1 5 96 smallPairMask_1_5_24 := by sorry





end D1Bound5
end
