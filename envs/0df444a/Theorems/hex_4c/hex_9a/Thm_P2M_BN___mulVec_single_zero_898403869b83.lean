-- Prove2me | Theorems.hex_4c.hex_9a.Thm_P2M_BN___mulVec_single_zero_898403869b83
-- name    : P2M_BN___mulVec_single_zero_898403869b83
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:32:35.722613+00:00
-- url     : https://prove2.me/theorems/4c9a3c4c-a0f0-5925-8fc5-6cda5cb31efb
-- title:
--   P2 M BN   mul Vec single zero 898403869b83: P2 M BN   mul Vec single zero 898403869b83
-- statement:
--   The P2 M BN   mul Vec single zero 898403869b83 construction uses the P2 M BN   mul Vec single zero 898403869b83 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Kernel/N.lean#L135-L142
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Kernel/N.lean#L135-L142

import Definitions.hex_e6.hex_26.Def_BN_Kernel_Data
import Definitions.hex_d9.hex_3a.Def_BN_TN_Basic
import Definitions.hex_dc.hex_be.Def_BN_TN_Convex
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Convex.Slope
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Definitions.hex_0f.hex_c1.Def_BN_Kernel_N
set_option autoImplicit true
open BN
open Function Matrix Set
open scoped Matrix
noncomputable section
variable {k : ℕ} (t : Fin k → ℝ) (q : Fin k → ℝ)

theorem P2M_BN___mulVec_single_zero_898403869b83 :
    𝒜 t q *ᵥ Pi.single 0 1 =
      Pi.single 0 1 + ∑ i, q i • v (t i) := by sorry

alias «BN».«𝒜_mulVec_single_zero» := P2M_BN___mulVec_single_zero_898403869b83
