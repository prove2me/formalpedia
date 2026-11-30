-- Prove2me | Theorems.hex_b8.hex_06.Thm_GlobalTheory_T_mInt_eq_integral_maMeasure
-- name    : GlobalTheory.T.mInt_eq_integral_maMeasure
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T09:17:41.745229+00:00
-- url     : https://prove2.me/theorems/b80685e4-9696-5ca4-85ed-6e16b51835c4
-- title:
--   T: m Int eq integral ma Measure
-- statement:
--   The T construction uses the m Int eq integral ma Measure property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/MixedDensityNonnegOffNullSetStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/MixedDensityNonnegOffNullSetStatement.lean#L8-L9

import Mathlib
import Definitions.hex_05.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MixedDensityNonnegOffNullSet
import Mathlib
import Definitions.hex_fb.hex_a6.Def_ReciprocityTheory_AnalyticForms_LeviForms_ConvExpandStatement
import Definitions.hex_69.hex_67.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MixedDensityNonnegOffNullSetStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Metric Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.AnForm.M.FinHolAtlas
open scoped ContDiff
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.mInt_eq_integral_maMeasure : ∀ {e : ℕ} {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X] (A : FinHolAtlas e X) (U : Set X) (P : Fin e → LocPot X) (f : Fin e → X → ℝ) (Θ : LocPot X), IsOpen U → (∀ j, volume ((A.chart j).target ∩ (A.chart j).symm ⁻¹' Uᶜ) = 0) → (∀ i, IsPotential A (P i)) → IsPotential A Θ → IsPsh A Θ → (∀ i, A.SmoothOn U (f i)) → (∀ i, IsPshOn A U (P i + LocPot.ofFun (f i) + Θ)) → ∀ g : X → ℝ, ContinuousOn g U → Integrable g (maMeasure A fun i => P i + LocPot.ofFun (f i) + Θ) → MIntegrable A (fun i => P i + LocPot.ofFun (f i) + Θ) g ∧ mInt A (fun i => P i + LocPot.ofFun (f i) + Θ) g = ∫ y, g y ∂(maMeasure A fun i => P i + LocPot.ofFun (f i) + Θ) := by sorry
