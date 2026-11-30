-- Prove2me | Theorems.hex_71.hex_d9.Thm_P2M_BN__Mat_isUnit_dd71d659b929
-- name    : P2M_BN__Mat_isUnit_dd71d659b929
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:31:04.659021+00:00
-- url     : https://prove2.me/theorems/71d9a372-bd17-4887-a948-8d1e85e64d37
-- title:
--   P2 M BN  Mat is Unit dd71d659b929: P2 M BN  Mat is Unit dd71d659b929
-- statement:
--   The P2 M BN  Mat is Unit dd71d659b929 construction uses the P2 M BN  Mat is Unit dd71d659b929 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Kernel/Data.lean#L208-L210
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Kernel/Data.lean#L208-L210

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

theorem P2M_BN__Mat_isUnit_dd71d659b929 (γ : ℝ) (hq : ∀ i, 0 < q i) (hγ : 0 < γ) :
    IsUnit (𝒦Mat t q γ) := by sorry

alias «BN».«𝒦Mat_isUnit» := P2M_BN__Mat_isUnit_dd71d659b929
