-- Prove2me | Theorems.hex_b7.hex_27.Thm_RMT_sampleCovarianceDeviation_tail_prefactor_le
-- name    : RMT.sampleCovarianceDeviation_tail_prefactor_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:33:18.613685+00:00
-- url     : https://prove2.me/theorems/b727da2e-5757-5e80-adeb-9704d1430640
-- title:
--   RMT: sample Covariance Deviation tail prefactor le
-- statement:
--   The RMT construction uses the sample Covariance Deviation tail prefactor le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/Basic.lean#L4028-L4131
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/Basic.lean#L4028-L4131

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

theorem RMT.sampleCovarianceDeviation_tail_prefactor_le {m n : ℕ} (hm : 0 < m)
    {K t : ℝ} (hK : 0 < K) :
    2 * 17 ^ n *
        exp (-(1 / (4 * hdpHansonWrightConstant)) *
          min (((m : ℝ) * sampleCovarianceDeviationHdpScale m n K t) ^ 2 /
              (K ^ 4 * (m : ℝ)))
            (((m : ℝ) * sampleCovarianceDeviationHdpScale m n K t) / K ^ 2)) ≤
      2 * exp (-(t ^ 2)) := by sorry
