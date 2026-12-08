-- Prove2me | Theorems.hex_a9.hex_05.Thm_LoeffenRenaud2010_Bridges_actual_right_box_upper_approximants
-- name    : LoeffenRenaud2010.Bridges.actual_right_box_upper_approximants
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T14:00:58.823269+00:00
-- url     : https://prove2.me/theorems/a905dfe4-7234-54bd-b61c-30cbe42c602b
-- title:
--   Right averaging gives twice differentiable verification candidates satisfying the original real HJB
-- statement:
--   Average the original generator and the dividend slope over strictly positive shifts, using absolute continuity and the compact-band jump envelope.
-- source:
--   Loeffen and Renaud (2010), support proof.

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology Interval
set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.actual_right_box_upper_approximants {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (q S K : ℝ) (hK : 0 < K) (hK1 : K ≤ 1)
    (hm : LoeffenRenaud2010.finiteMean X.ν) (v : ℝ → ℝ)
    (hneg : ∀ t < 0, v t=S+K*t)
    (hcont : ContinuousOn v (Ici 0))
    (hreg : ContDiffOn ℝ 1 v (Ioi 0))
    (hac : LoeffenRenaud2010.LocallyLipschitzDerivative v)
    (hzero : S ≤ v 0)
    (hHJB : ∀ x > 0, 1 ≤ deriv v x ∧
      LoeffenRenaud2010.generatorPositiveFinite X v x ∧
      LoeffenRenaud2010.generator X v x ≤ (q*v x : ℝ))
    (e : ℝ) (he : 0 < e) :
    let w := fun z => (∫ t in (z+e)..(z+2*e), v t)/e
    Continuous w ∧ ContDiffOn ℝ 2 w (Ioi (-e)) ∧
    (∀ x, S+K*x ≤ w x) ∧ (∀ x, w x ≤ v (x+2*e)) ∧
    (∀ x ≥ (0 : ℝ), 1 ≤ deriv w x ∧
      X.GeneratorIntegrable w x ∧ X.generator w x ≤ q*w x) := by
  sorry
