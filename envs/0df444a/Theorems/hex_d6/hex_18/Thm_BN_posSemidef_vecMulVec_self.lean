-- Prove2me | Theorems.hex_d6.hex_18.Thm_BN_posSemidef_vecMulVec_self
-- name    : BN.posSemidef_vecMulVec_self
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:54:15.015733+00:00
-- url     : https://prove2.me/theorems/d618ee9f-8726-5d7b-910b-54a149b66535
-- title:
--   BN: pos Semidef vec Mul Vec self
-- statement:
--   The BN construction uses the pos Semidef vec Mul Vec self property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/CP/Basic.lean#L79-L85
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/CP/Basic.lean#L79-L85

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.PosDef
import Definitions.hex_a7.hex_b2.Def_BN_CP_Basic
set_option autoImplicit true
open Matrix
open BN
variable {n : Type*} [Fintype n] [DecidableEq n]
omit [DecidableEq n]

theorem BN.posSemidef_vecMulVec_self (p : n → ℝ) : (vecMulVec p p).PosSemidef := by sorry
