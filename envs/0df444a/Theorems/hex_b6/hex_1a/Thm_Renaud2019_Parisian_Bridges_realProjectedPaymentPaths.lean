-- Prove2me | Theorems.hex_b6.hex_1a.Thm_Renaud2019_Parisian_Bridges_realProjectedPaymentPaths
-- name    : Renaud2019.Parisian.Bridges.realProjectedPaymentPaths
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T02:20:01.799945+00:00
-- url     : https://prove2.me/theorems/b61a99e6-ddea-5763-8c38-7674ef82c1e0
-- title:
--   Projected paths and payment limits
-- statement:
--   Extend positive time by the nonnegative projection, preserving the needed path measurability and limits.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
import Theorems.hex_d5.hex_54.Thm_AvramDividend_Classical_chat04_levy_joint_time_state_measurable
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Topology.Order.LeftRightLim
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem Renaud2019.Parisian.Bridges.realProjectedPaymentPaths {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (D : ℝ≥0 → Ω → ℝ) (hD : IsDividendStrategy 𝓕 D) (ω : Ω) :
    let X (s : ℝ) := L.X s.toNNReal ω
    let d (s : ℝ) := D s.toNNReal ω
    let r (s : ℝ) := rightLimit D s.toNNReal ω
    Measurable X ∧ Monotone d ∧ Measurable r ∧
      (∀ s ≥ 0, ContinuousWithinAt X (Ici s) s) ∧
      (∀ s > 0, Tendsto d (𝓝[<] s) (𝓝 (d s))) ∧
      (∀ s ≥ 0, Tendsto d (𝓝[>] s) (𝓝 (r s))) := by sorry
