-- Prove2me | Theorems.hex_85.hex_59.Thm_RMT_sampleCovarianceDeviationOperatorNorm_event_subset_quarter_centered_quadratic_net
-- name    : RMT.sampleCovarianceDeviationOperatorNorm_event_subset_quarter_centered_quadratic_net
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:30:55.111159+00:00
-- url     : https://prove2.me/theorems/855950e0-9219-564c-bf20-50f9af252b2b
-- title:
--   RMT: sample Covariance Deviation Operator Norm event subset quarter centered quadratic net
-- statement:
--   The RMT construction uses the sample Covariance Deviation Operator Norm event subset quarter centered quadratic net property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/Basic.lean#L982-L1004
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/Basic.lean#L982-L1004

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

theorem RMT.sampleCovarianceDeviationOperatorNorm_event_subset_quarter_centered_quadratic_net
    {m n : ℕ} {A : Fin m → Fin n → Ω → ℝ} {u : ℝ}
    (N : CenteredMatrixBilinearNet n n (1 / 4)) (hu : 0 ≤ u) :
    {ω | 2 * u < sampleCovarianceDeviationOperatorNorm (randomMatrix A ω)} ⊆
      ⋃ x ∈ N.domainNet,
        {ω |
          u < |(m : ℝ)⁻¹ * ‖(randomMatrix A ω).toEuclideanLin x‖ ^ 2 - ‖x‖ ^ 2|} := by sorry
