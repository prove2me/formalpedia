-- Prove2me | Theorems.hex_59.hex_7d.Thm_RMT_subGaussianPsi2Norm_le_maxMatrixEntrySubGaussianPsi2Norm
-- name    : RMT.subGaussianPsi2Norm_le_maxMatrixEntrySubGaussianPsi2Norm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:29:22.632462+00:00
-- url     : https://prove2.me/theorems/597ddca7-529e-5c85-8dab-61ea762cd51b
-- title:
--   RMT: sub Gaussian Psi2 Norm le max Matrix Entry Sub Gaussian Psi2 Norm
-- statement:
--   The RMT construction uses the sub Gaussian Psi2 Norm le max Matrix Entry Sub Gaussian Psi2 Norm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/Basic.lean#L1322-L1326
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/Basic.lean#L1322-L1326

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

theorem RMT.subGaussianPsi2Norm_le_maxMatrixEntrySubGaussianPsi2Norm {m n : ℕ}
    (A : Fin m → Fin n → Ω → ℝ) (μ : Measure Ω) (i : Fin m) (j : Fin n) :
    subGaussianPsi2Norm (A i j) μ ≤ maxMatrixEntrySubGaussianPsi2Norm A μ := by sorry
