-- Prove2me | Theorems.hex_78.hex_d4.Thm_LevyStochCalc_ImportAudit_uniformIntegrable_of_countable_false
-- name    : LevyStochCalc.ImportAudit.uniformIntegrable_of_countable_false
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T11:10:29.241243+00:00
-- url     : https://prove2.me/theorems/78d48bf5-d815-514d-ba27-f0383f4c3a46
-- title:
--   Counterexample to uniform integrability of a countable quasimartingale
-- statement:
--   The complete universe-polymorphic universal assertion of ProbabilityTheory.uniformIntegrable_of_countable is false. A nonnegative supermartingale on a countable bounded time domain has constant L1 norm at finite times and fails uniform integrability. This theorem records the exact negation independently of the original verifier disproof-mode universe error.
-- source:
--   Local Lean 4.33.1 counterexample to eff7de61-d944-4a15-8b17-3b934ba58e50; original theorem from LevyStochCalc/BrownianMotion.

import Definitions.hex_3c.hex_0d.Def_BrownianMotion_StochasticIntegral_Quasimartingale_MaximalInequality_F002
import Mathlib.Probability.Distributions.Geometric
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.Order.BoundedOrder.Basic
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology ProbabilityTheory.SimpleProcess

universe u v

theorem LevyStochCalc.ImportAudit.uniformIntegrable_of_countable_false : ¬ (∀ {ι : Type u} {Ω : Type v} [LinearOrder ι]
    {mΩ : MeasurableSpace Ω} {𝓕 : Filtration ι mΩ} {μ : Measure Ω}
    {X : ι → Ω → ℝ} [OrderBot ι] {T : Set ι} {t : ι}
    [IsFiniteMeasure μ] (hX : IsRealQuasimartingale 𝓕 X μ)
    (hT : T.Countable), UniformIntegrable (fun s : (T ∩ Set.Iic t : Set ι) ↦ X s) 1 μ) := by sorry
