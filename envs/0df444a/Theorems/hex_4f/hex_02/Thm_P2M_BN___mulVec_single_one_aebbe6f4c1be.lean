-- Prove2me | Theorems.hex_4f.hex_02.Thm_P2M_BN___mulVec_single_one_aebbe6f4c1be
-- name    : P2M_BN___mulVec_single_one_aebbe6f4c1be
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:32:48.675744+00:00
-- url     : https://prove2.me/theorems/4f02228d-394f-4e94-9da0-1ef6893924ef
-- title:
--   P2 M BN   mul Vec single one aebbe6f4c1be: P2 M BN   mul Vec single one aebbe6f4c1be
-- statement:
--   The P2 M BN   mul Vec single one aebbe6f4c1be construction uses the P2 M BN   mul Vec single one aebbe6f4c1be property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Kernel/N.lean#L144-L151
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Kernel/N.lean#L144-L151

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

theorem P2M_BN___mulVec_single_one_aebbe6f4c1be :
    𝒜 t q *ᵥ Pi.single 1 1 =
      Pi.single 1 1 + ∑ i, (q i * (-Real.sqrt 2 * t i)) • v (t i) := by sorry

alias «BN».«𝒜_mulVec_single_one» := P2M_BN___mulVec_single_one_aebbe6f4c1be
