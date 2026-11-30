-- Prove2me | Theorems.hex_b1.hex_c5.Thm_GlobalTheory_T_smooth_in_compatible_chart
-- name    : GlobalTheory.T.smooth_in_compatible_chart
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T11:30:55.223562+00:00
-- url     : https://prove2.me/theorems/b1c59f25-508c-507d-b714-5d46c16b993d
-- title:
--   T: smooth in compatible chart
-- statement:
--   The T construction uses the smooth in compatible chart property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/SmoothInCompatibleChartStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/SmoothInCompatibleChartStatement.lean#L8-L9

import Mathlib
import Definitions.hex_b7.hex_b1.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SmoothInCompatibleChart
import Definitions.hex_bd.hex_4f.Def_ReciprocityTheory_AnalyticForms_LeviForms_IsRegFamilyInhabitStatement
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_28.hex_98.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SmoothInCompatibleChartStatement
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

theorem GlobalTheory.T.smooth_in_compatible_chart : ∀ (e : ℕ) (X : Type) [TopologicalSpace X] (A : FinHolAtlas e X) (ψ : OpenPartialHomeomorph X (Fin e → ℂ)) (U : Set X) (g : X → ℝ), IsCompatChart A ψ → IsOpen U → A.SmoothOn U g → ∀ z ∈ ψ.target, ψ.symm z ∈ U → ContDiffAt ℝ ∞ (g ∘ ψ.symm) z := by sorry
