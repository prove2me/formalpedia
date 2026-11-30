-- Prove2me | Theorems.hex_93.hex_be.Thm_GlobalTheory_T_levi_zero_in_compatible_chart
-- name    : GlobalTheory.T.levi_zero_in_compatible_chart
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T11:29:27.463635+00:00
-- url     : https://prove2.me/theorems/93be284d-d89a-4d5e-937f-5fc88aec8a7f
-- title:
--   T: levi zero in compatible chart
-- statement:
--   The T construction uses the levi zero in compatible chart property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/LeviZeroInCompatibleChartStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/LeviZeroInCompatibleChartStatement.lean#L8-L9

import Mathlib
import Definitions.hex_1e.hex_eb.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LeviZeroInCompatibleChart
import Definitions.hex_bd.hex_4f.Def_ReciprocityTheory_AnalyticForms_LeviForms_IsRegFamilyInhabitStatement
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_23.hex_58.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LeviZeroInCompatibleChartStatement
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

theorem GlobalTheory.T.levi_zero_in_compatible_chart : ∀ (e : ℕ) (X : Type) [TopologicalSpace X] (A : FinHolAtlas e X) (ψ : OpenPartialHomeomorph X (Fin e → ℂ)) (U : Set X) (g : X → ℝ), IsCompatChart A ψ → IsOpen U → A.SmoothOn U g → (∀ j, ∀ y ∈ (A.chart j).target ∩ (A.chart j).symm ⁻¹' U, ∀ w, levi (g ∘ (A.chart j).symm) y w = 0) → ∀ z ∈ ψ.target, ψ.symm z ∈ U → ∀ w, levi (g ∘ ψ.symm) z w = 0 := by sorry
