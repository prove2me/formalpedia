-- Prove2me | Theorems.hex_60.hex_b2.Thm_RMT_matrixOperatorNorm_le_two_mul_of_quarter_centered_bilinear_net
-- name    : RMT.matrixOperatorNorm_le_two_mul_of_quarter_centered_bilinear_net
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:29:08.731065+00:00
-- url     : https://prove2.me/theorems/60b27157-7a55-5eff-9b98-162d1201a92b
-- title:
--   RMT: matrix Operator Norm le two mul of quarter centered bilinear net
-- statement:
--   The standard `ε = 1/4` matrix-net reduction used in HDP's proof of Theorem 4.4.3.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/Basic.lean#L780-L791
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/Basic.lean#L780-L791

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

theorem RMT.matrixOperatorNorm_le_two_mul_of_quarter_centered_bilinear_net {m n : ℕ} {u : ℝ}
    (A : Matrix (Fin m) (Fin n) ℝ) (N : CenteredMatrixBilinearNet m n (1 / 4))
    (hu : 0 ≤ u)
    (hnet : ∀ x ∈ N.domainNet, ∀ y ∈ N.codomainNet,
      |inner ℝ (A.toEuclideanLin x) y| ≤ u) :
    matrixOperatorNorm A ≤ 2 * u := by sorry
