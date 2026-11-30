-- Prove2me | Theorems.hex_d1.hex_15.Thm_BN_posSemidef_hadamard_self
-- name    : BN.posSemidef_hadamard_self
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:41:37.517136+00:00
-- url     : https://prove2.me/theorems/d1156207-0a8a-5a61-bf52-30109e5c916a
-- title:
--   BN: pos Semidef hadamard self
-- statement:
--   The entrywise square of a real PSD matrix is PSD.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Basic/Inner.lean#L221-L223
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Basic/Inner.lean#L221-L223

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

theorem BN.posSemidef_hadamard_self [Fintype n] [DecidableEq n]
    {X : Matrix n n ℝ} (hX : X.PosSemidef) : (X ⊙ X).PosSemidef := by sorry
