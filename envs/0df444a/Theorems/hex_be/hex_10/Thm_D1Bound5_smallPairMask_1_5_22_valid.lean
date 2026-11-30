-- Prove2me | Theorems.hex_be.hex_10.Thm_D1Bound5_smallPairMask_1_5_22_valid
-- name    : D1Bound5.smallPairMask_1_5_22_valid
-- status  : Proved
-- author  : @tp
-- created : 2026-10-24T01:37:38.542296+00:00
-- url     : https://prove2.me/theorems/be106bd1-957b-4566-9548-0da4341ec0c8
-- title:
--   Validity of coordinate square mask smallPairMask_1_5_22
-- statement:
--   The mask `smallPairMask_1_5_22` accepts every square modulo 83 in the quadratic coordinate algebra with relation ω² = τω − ν, where τ = 1 and ν = 5. This includes the zero square.
-- source:
--   D1Bound5/SmallPairSieve_1_5.lean, lines 118-120, SHA-256 c3b18f5f92d3bd3049e97d354d5517844eb8013847c09db6dcd9e0cf4f226890. Project: https://github.com/tomislav-math/d1-bound5-lean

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




































































theorem _root_.D1Bound5.smallPairMask_1_5_22_valid : CoordinateSquareMaskValid 1 5 82 smallPairMask_1_5_22 := by sorry











end D1Bound5
end
