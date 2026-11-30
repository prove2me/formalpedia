-- Prove2me | Theorems.hex_c1.hex_c9.Thm_P2M_BN___apply_a711fad19abf
-- name    : P2M_BN___apply_a711fad19abf
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:46:49.522054+00:00
-- url     : https://prove2.me/theorems/c1c96e18-afea-5c8b-9b94-c637b2daa0a3
-- title:
--   P2 M BN   apply a711fad19abf: P2 M BN   apply a711fad19abf
-- statement:
--   The P2 M BN   apply a711fad19abf construction uses the P2 M BN   apply a711fad19abf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Kernel/Data.lean#L109-L114
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Kernel/Data.lean#L109-L114

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Definitions.hex_e6.hex_26.Def_BN_Kernel_Data
set_option autoImplicit true
open BN
open Matrix
open scoped Matrix
noncomputable section
variable {k : ℕ} (t : Fin k → ℝ) (q : Fin k → ℝ)

theorem P2M_BN___apply_a711fad19abf (i j : Fin 3) :
    𝒜 t q i j =
      (if i = j then (1 : ℝ) else 0) + ∑ r, q r * v (t r) i * v (t r) j := by sorry

alias «BN».«𝒜_apply» := P2M_BN___apply_a711fad19abf
