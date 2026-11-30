-- Prove2me | Theorems.hex_96.hex_bf.Thm_RMT_conjTranspose_mul_self_toEuclideanLin
-- name    : RMT.conjTranspose_mul_self_toEuclideanLin
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:30:08.639381+00:00
-- url     : https://prove2.me/theorems/96bf9689-8e22-5bce-8e2d-6c66f3fda986
-- title:
--   RMT: conj Transpose mul self to Euclidean Lin
-- statement:
--   The Euclidean linear map associated to `AᵀA` is `A† ∘ A`.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/Basic.lean#L115-L123
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/Basic.lean#L115-L123

import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Definitions.hex_20.hex_0e.Def_SLT_HansonWright
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Definitions.hex_37.hex_81.Def_SLT_RMT_Basic
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Filter
open scoped BigOperators NNReal Topology
noncomputable section
open RMT
variable {Ω : Type*} [MeasurableSpace Ω]
omit [MeasurableSpace Ω]

theorem RMT.conjTranspose_mul_self_toEuclideanLin {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) :
    (A.conjTranspose * A).toEuclideanLin =
      LinearMap.adjoint A.toEuclideanLin ∘ₗ A.toEuclideanLin := by sorry
