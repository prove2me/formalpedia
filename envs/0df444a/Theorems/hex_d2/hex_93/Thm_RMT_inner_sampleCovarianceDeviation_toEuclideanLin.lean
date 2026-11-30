-- Prove2me | Theorems.hex_d2.hex_93.Thm_RMT_inner_sampleCovarianceDeviation_toEuclideanLin
-- name    : RMT.inner_sampleCovarianceDeviation_toEuclideanLin
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:28:53.389517+00:00
-- url     : https://prove2.me/theorems/d2936370-61ad-5861-aec1-adc6f13e5f5b
-- title:
--   RMT: inner sample Covariance Deviation to Euclidean Lin
-- statement:
--   The RMT construction uses the inner sample Covariance Deviation to Euclidean Lin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/Basic.lean#L136-L190
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/Basic.lean#L136-L190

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

theorem RMT.inner_sampleCovarianceDeviation_toEuclideanLin {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    inner ℝ ((sampleCovarianceDeviation A).toEuclideanLin x) x =
      (m : ℝ)⁻¹ * ‖A.toEuclideanLin x‖ ^ 2 - ‖x‖ ^ 2 := by sorry
