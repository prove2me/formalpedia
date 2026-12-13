-- Prove2me | Theorems.hex_55.hex_58.Thm_KLP2012_Bridges_controlledRiskProcessCadlag
-- name    : KLP2012.Bridges.controlledRiskProcessCadlag
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T17:50:10.607088+00:00
-- url     : https://prove2.me/theorems/5558efd5-8eff-56c2-8a21-14e166e478e9
-- title:
--   Adapted jointly measurable càdlàg risk reserve under a bounded rate
-- statement:
--   The cumulative rate is continuous and adapted, while the actual Lévy sample path is càdlàg.
-- source:
--   Kyprianou, Loeffen and Pérez (2012), https://arxiv.org/abs/1008.2363

import Mathlib
import Definitions.hex_c3.hex_38.Def_KLP2012_Model
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem KLP2012.Bridges.controlledRiskProcessCadlag {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (x δ : ℝ) (l : ℝ≥0 → Ω → ℝ) (hl : KLP2012.AdmissibleRate X x δ l) :
    let U := KLP2012.riskProcess X x l
    Adapted 𝓕 U ∧ Measurable (Function.uncurry U) ∧
    (∀ ω t,ContinuousWithinAt (U · ω) (Ici t) t) ∧
    (∀ ω t,0 < t → ∃ v,Tendsto (U · ω) (𝓝[<] t) (𝓝 v))  := by sorry
