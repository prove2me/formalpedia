-- Prove2me | Theorems.hex_5c.hex_a1.Thm_GlobalTheory_T_smoothOn_of_chart_composition
-- name    : GlobalTheory.T.smoothOn_of_chart_composition
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T11:31:01.618256+00:00
-- url     : https://prove2.me/theorems/5ca18b77-1925-45f9-8fa5-85e8a5f21175
-- title:
--   T: smooth On of chart composition
-- statement:
--   The T construction uses the smooth On of chart composition property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/SmoothOnOfChartCompositionStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/SmoothOnOfChartCompositionStatement.lean#L8-L9

import Mathlib
import Definitions.hex_a4.hex_e3.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SmoothOnOfChartComposition
import Definitions.hex_bd.hex_4f.Def_ReciprocityTheory_AnalyticForms_LeviForms_IsRegFamilyInhabitStatement
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_14.hex_22.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SmoothOnOfChartCompositionStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P Filter Topology
open scoped ContDiff
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.smoothOn_of_chart_composition : ∀ (e : ℕ) (X : Type) [TopologicalSpace X] (A : FinHolAtlas e X) (ψ : OpenPartialHomeomorph X (Fin e → ℂ)) (O : Set (Fin e → ℂ)) (G : (Fin e → ℂ) → ℝ), IsCompatChart A ψ → IsOpen O → O ⊆ ψ.target → ContDiffOn ℝ ∞ G O → A.SmoothOn (ψ.source ∩ ψ ⁻¹' O) (G ∘ ψ) := by sorry
