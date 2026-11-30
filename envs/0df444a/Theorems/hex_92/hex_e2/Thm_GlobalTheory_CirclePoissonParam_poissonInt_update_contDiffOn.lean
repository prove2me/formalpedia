-- Prove2me | Theorems.hex_92.hex_e2.Thm_GlobalTheory_CirclePoissonParam_poissonInt_update_contDiffOn
-- name    : GlobalTheory.CirclePoissonParam.poissonInt_update_contDiffOn
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T10:28:32.478143+00:00
-- url     : https://prove2.me/theorems/92e2f97b-87fe-4b1c-98e7-5d67569a0751
-- title:
--   Circle Poisson Param: poisson Int update cont Diff On
-- statement:
--   The Circle Poisson Param construction uses the poisson Int update cont Diff On property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PoissonIntegralSmoothOffAxes.lean#L22-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PoissonIntegralSmoothOffAxes.lean#L22-L119

import Mathlib
import Definitions.hex_9b.hex_1b.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshPoisson
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_da.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PoissonIntegralSmoothOffAxes
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology Set Metric MeasureTheory ReciprocityTheory.AnForm
open scoped ContDiff Convolution
noncomputable section
open GlobalTheory GlobalTheory.CirclePoissonParam
open Real

theorem GlobalTheory.CirclePoissonParam.poissonInt_update_contDiffOn (e : ℕ) (S : Finset (Fin e)) (i : Fin e) (c : Fin e → ℂ)
    (R r : ℝ) (f : (Fin e → ℂ) → ℝ) (hr : 0 < r) (hrR : r < R) (hci : c i = 0)
    (hf : ContDiffOn ℝ ∞ f {z | z ∈ Metric.ball c R ∧ ∀ k ∈ insert i S, z k ≠ 0}) :
    ContDiffOn ℝ ∞ (fun z => ReciprocityTheory.AnForm.A.poissonInt (fun ζ => f (Function.update z i ζ)) r (z i))
      {z | z ∈ Metric.ball c r ∧ ∀ k ∈ S, z k ≠ 0} := by sorry
