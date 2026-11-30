-- Prove2me | Theorems.hex_b8.hex_58.Thm_GroundTheory_Automorphic_Sobolev_integral_norm_bump_le
-- name    : GroundTheory.Automorphic.Sobolev.integral_norm_bump_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T08:19:37.099257+00:00
-- url     : https://prove2.me/theorems/b858e1c3-eef3-56d4-a520-5b5f8795da37
-- title:
--   Sobolev: integral norm bump le
-- statement:
--   The Sobolev construction uses the integral norm bump le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/PartialDifferential/EllipticLocalRegularity.lean#L271-L279
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/PartialDifferential/EllipticLocalRegularity.lean#L271-L279

import Mathlib
import Definitions.hex_7a.hex_e0.Def_GroundTheory_AutomorphicForms_PartialDifferential_EllipticLocal
import Definitions.hex_03.hex_11.Def_GroundTheory_AutomorphicForms_PartialDifferential_EllipticLocalRegularity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.Sobolev
open TemperedDistribution MeasureTheory FourierTransform LineDeriv
open scoped SchwartzMap ENNReal ContDiff
noncomputable section
set_option linter.unusedSectionVars false
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

theorem GroundTheory.Automorphic.Sobolev.integral_norm_bump_le (x₀ : E) {r : ℝ} (hr : 0 < r) :
    ∫ x, ‖bump x₀ hr x‖ ≤ volume.real (Metric.closedBall x₀ (2 * r)) := by sorry
