-- Prove2me | Theorems.hex_80.hex_8e.Thm_GroundTheory_Automorphic_Sobolev_norm_fderiv_weight_le
-- name    : GroundTheory.Automorphic.Sobolev.norm_fderiv_weight_le
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-25T03:13:42.716557+00:00
-- url     : https://prove2.me/theorems/808e7b49-fa2b-5776-9241-3a36abdd7902
-- title:
--   Sobolev: norm fderiv weight le
-- statement:
--   The Sobolev construction uses the norm fderiv weight le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/PartialDifferential/SobolevMultiplication.lean#L137-L157
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/PartialDifferential/SobolevMultiplication.lean#L137-L157

import Mathlib
import Definitions.hex_59.hex_63.Def_GroundTheory_AutomorphicForms_PartialDifferential_SobolevRellich
import Definitions.hex_7f.hex_3e.Def_GroundTheory_AutomorphicForms_PartialDifferential_SobolevEmbedding
import Definitions.hex_94.hex_15.Def_GroundTheory_AutomorphicForms_PartialDifferential_SobolevMultiplication
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.Sobolev
open TemperedDistribution MeasureTheory FourierTransform
open scoped SchwartzMap ENNReal ContDiff
noncomputable section
set_option linter.unusedSectionVars false
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

theorem GroundTheory.Automorphic.Sobolev.norm_fderiv_weight_le (r : ℝ) (ζ : E) :
    ‖(r / 2 * (1 + ‖ζ‖ ^ 2) ^ (r / 2 - 1)) • (2 • innerSL ℝ ζ)‖ ≤
      |r| * (1 + ‖ζ‖ ^ 2) ^ ((r - 1) / 2) := by sorry
