-- Prove2me | Theorems.hex_4f.hex_6e.Thm_integrable_ciSup_abs_of_fintype
-- name    : integrable_ciSup_abs_of_fintype
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:51:17.498139+00:00
-- url     : https://prove2.me/theorems/4f6e9666-d6cd-5d92-b5ed-3b0484edba53
-- title:
--   integrable ci Sup abs of fintype: integrable ci Sup abs of fintype
-- statement:
--   A finite supremum of absolute values of integrable real-valued functions is integrable.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/SubGaussian.lean#L371-L376
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/SubGaussian.lean#L371-L376

import Definitions.hex_12.hex_50.Def_SLT_MeasureInfrastructure
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Topology.Order.OrderClosed
import Definitions.hex_fc.hex_00.Def_SLT_SubGaussian
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Set Metric Filter
open scoped ENNReal BigOperators NNReal Topology
noncomputable section
universe u v
variable {Ω : Type u} [MeasurableSpace Ω] {A : Type v} [PseudoMetricSpace A]

theorem integrable_ciSup_abs_of_fintype {Ω : Type*} [MeasurableSpace Ω]
    {ι : Type*} [Fintype ι] [Nonempty ι]
    {Y : ι → Ω → ℝ} {μ : Measure Ω}
    (h_int : ∀ i, Integrable (Y i) μ) :
    Integrable (fun x => ⨆ i, |Y i x|) μ := by sorry
