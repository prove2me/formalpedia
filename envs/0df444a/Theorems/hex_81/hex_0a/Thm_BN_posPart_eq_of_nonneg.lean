-- Prove2me | Theorems.hex_81.hex_0a.Thm_BN_posPart_eq_of_nonneg
-- name    : BN.posPart_eq_of_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:41:15.643961+00:00
-- url     : https://prove2.me/theorems/810a3d2b-f52e-4aa5-a24a-589194110d6e
-- title:
--   BN: pos Part eq of nonneg
-- statement:
--   The BN construction uses the pos Part eq of nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Basic/Inner.lean#L93-L95
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Basic/Inner.lean#L93-L95

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Hadamard
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.LinearAlgebra.Matrix.Trace
import Definitions.hex_1d.hex_37.Def_BN_Basic_Inner
set_option autoImplicit true
open BN
open Matrix
open scoped Matrix
variable {m n : Type*}

theorem BN.posPart_eq_of_nonneg (X : Matrix m n ℝ) {i : m} {j : n}
    (h : 0 ≤ X i j) : posPart X i j = X i j := by sorry
