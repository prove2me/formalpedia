-- Prove2me | Theorems.hex_8f.hex_d9.Thm_QEC_Coding_HighDimensionalExpander_CartwrightSteger_constantMatrix_mem_cyclicAlgebra
-- name    : QEC.Coding.HighDimensionalExpander.CartwrightSteger.constantMatrix_mem_cyclicAlgebra
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-06T12:28:54.57532+00:00
-- url     : https://prove2.me/theorems/8fd98b39-cf85-45e5-a996-74ed6ac6f134
-- title:
--   Cartwright Steger: constant Matrix mem cyclic Algebra
-- statement:
--   The Cartwright Steger construction uses the constant Matrix mem cyclic Algebra property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/HighDimensionalExpander/CartwrightSteger/CyclicAlgebra/CyclicAlgebra.lean#L376-L380
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/HighDimensionalExpander/CartwrightSteger/CyclicAlgebra/CyclicAlgebra.lean#L376-L380

import Definitions.hex_89.hex_56.Def_QEC_Coding_HighDimensionalExpander_CartwrightSteger_Arithmetic_Arithmetic
import Mathlib.LinearAlgebra.Matrix.Notation
import Definitions.hex_69.hex_a6.Def_QEC_Coding_HighDimensionalExpander_CartwrightSteger_CyclicAlgebra_CyclicAlgebra
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.HighDimensionalExpander QEC.Coding.HighDimensionalExpander.CartwrightSteger
open scoped MatrixGroups RatFunc

theorem QEC.Coding.HighDimensionalExpander.CartwrightSteger.constantMatrix_mem_cyclicAlgebra (P : BasePrime) (r : Rank)
    (c : ConstantExtension P r) :
    constantMatrix P r c ∈ CyclicAlgebra P r := by sorry
