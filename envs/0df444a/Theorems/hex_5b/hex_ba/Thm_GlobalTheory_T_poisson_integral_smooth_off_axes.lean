-- Prove2me | Theorems.hex_5b.hex_ba.Thm_GlobalTheory_T_poisson_integral_smooth_off_axes
-- name    : GlobalTheory.T.poisson_integral_smooth_off_axes
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T11:32:57.604546+00:00
-- url     : https://prove2.me/theorems/5bbafdd8-c240-4ef1-bd52-802e981d253a
-- title:
--   T: poisson integral smooth off axes
-- statement:
--   The T construction uses the poisson integral smooth off axes property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PoissonIntegralSmoothOffAxesStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PoissonIntegralSmoothOffAxesStatement.lean#L9-L10

import Mathlib
import Definitions.hex_da.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PoissonIntegralSmoothOffAxes
import Mathlib
import Definitions.hex_9b.hex_1b.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshPoisson
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_1d.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PoissonIntegralSmoothOffAxesStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology Set Metric MeasureTheory ReciprocityTheory.AnForm
open scoped ContDiff
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.poisson_integral_smooth_off_axes : ∀ (e : ℕ) (S : Finset (Fin e)) (i : Fin e) (c : Fin e → ℂ) (R r : ℝ) (f : (Fin e → ℂ) → ℝ), 0 < r → r < R → c i = 0 → ContDiffOn ℝ ∞ f {z | z ∈ Metric.ball c R ∧ ∀ k ∈ insert i S, z k ≠ 0} → ContDiffOn ℝ ∞ (fun z => ReciprocityTheory.AnForm.A.poissonInt (fun ζ => f (Function.update z i ζ)) r (z i)) {z | z ∈ Metric.ball c r ∧ ∀ k ∈ S, z k ≠ 0} := by sorry
