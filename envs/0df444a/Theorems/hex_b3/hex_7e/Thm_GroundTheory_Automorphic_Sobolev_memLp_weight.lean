-- Prove2me | Theorems.hex_b3.hex_7e.Thm_GroundTheory_Automorphic_Sobolev_memLp_weight
-- name    : GroundTheory.Automorphic.Sobolev.memLp_weight
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T08:20:22.797855+00:00
-- url     : https://prove2.me/theorems/b37e7af9-3d39-4ded-bf1f-806e48902005
-- title:
--   Sobolev: mem Lp weight
-- statement:
--   The Sobolev construction uses the mem Lp weight property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/PartialDifferential/EllipticLocalRegularity.lean#L308-L318
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/PartialDifferential/EllipticLocalRegularity.lean#L308-L318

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

theorem GroundTheory.Automorphic.Sobolev.memLp_weight {t : ℝ} (ht : t < -(Module.finrank ℝ E : ℝ) / 2) :
    MemLp (weight t : E → ℂ) 2 volume := by sorry
