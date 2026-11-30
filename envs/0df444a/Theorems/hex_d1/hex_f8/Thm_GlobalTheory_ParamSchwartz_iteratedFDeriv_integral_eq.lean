-- Prove2me | Theorems.hex_d1.hex_f8.Thm_GlobalTheory_ParamSchwartz_iteratedFDeriv_integral_eq
-- name    : GlobalTheory.ParamSchwartz.iteratedFDeriv_integral_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T10:00:00.422932+00:00
-- url     : https://prove2.me/theorems/d1f84f3e-5e7b-4d5a-88bc-6e712d77cca1
-- title:
--   Param Schwartz: iterated FDeriv integral eq
-- statement:
--   The Param Schwartz construction uses the iterated FDeriv integral eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchwartzValuedIntegralLinear.lean#L33-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchwartzValuedIntegralLinear.lean#L33-L56

import Mathlib
import Definitions.hex_a0.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzValuedIntegralLinear
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Topology
open scoped ContDiff
open GlobalTheory GlobalTheory.ParamSchwartz
variable {Ω E F' : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F'] [NormedSpace ℝ F'] [CompleteSpace F']

theorem GlobalTheory.ParamSchwartz.iteratedFDeriv_integral_eq (g : Ω → E → F') (hg : ∀ t, ContDiff ℝ ∞ (g t))
    (hmeas : ∀ (n : ℕ) y, AEStronglyMeasurable (fun t => iteratedFDeriv ℝ n (g t) y) μ)
    (b : ℕ → Ω → ℝ) (hb : ∀ n, Integrable (b n) μ)
    (hbd : ∀ n t y, ‖iteratedFDeriv ℝ n (g t) y‖ ≤ b n t) (k : ℕ) :
    iteratedFDeriv ℝ k (fun y => ∫ t, g t y ∂μ) = fun y => ∫ t, iteratedFDeriv ℝ k (g t) y ∂μ := by sorry
