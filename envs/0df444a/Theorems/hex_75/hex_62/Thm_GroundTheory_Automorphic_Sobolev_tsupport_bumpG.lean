-- Prove2me | Theorems.hex_75.hex_62.Thm_GroundTheory_Automorphic_Sobolev_tsupport_bumpG
-- name    : GroundTheory.Automorphic.Sobolev.tsupport_bumpG
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T08:03:32.839941+00:00
-- url     : https://prove2.me/theorems/75623e56-da2f-4857-86f6-7abd60a0bc37
-- title:
--   Sobolev: tsupport bump G
-- statement:
--   The Sobolev construction uses the tsupport bump G property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/PartialDifferential/EllipticLocalRegularity.lean#L48-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/PartialDifferential/EllipticLocalRegularity.lean#L48-L53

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

theorem GroundTheory.Automorphic.Sobolev.tsupport_bumpG (x₀ : E) {r R : ℝ} (hr : 0 < r) (hrR : r < R) :
    tsupport (bumpG x₀ hr hrR : E → ℂ) ⊆ Metric.closedBall x₀ R := by sorry
