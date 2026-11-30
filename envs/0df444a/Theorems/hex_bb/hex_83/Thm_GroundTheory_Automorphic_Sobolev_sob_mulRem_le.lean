-- Prove2me | Theorems.hex_bb.hex_83.Thm_GroundTheory_Automorphic_Sobolev_sob_mulRem_le
-- name    : GroundTheory.Automorphic.Sobolev.sob_mulRem_le
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-25T03:14:53.134673+00:00
-- url     : https://prove2.me/theorems/bb833479-baf0-4097-981b-8283bb5e796b
-- title:
--   Sobolev: sob mul Rem le
-- statement:
--   The Sobolev construction uses the sob mul Rem le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/PartialDifferential/SobolevMultiplication.lean#L587-L595
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/PartialDifferential/SobolevMultiplication.lean#L587-L595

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
variable (χ : 𝓢(E, ℂ))

theorem GroundTheory.Automorphic.Sobolev.sob_mulRem_le (χ : 𝓢(E, ℂ)) (r a : ℝ) {u : 𝓢'(E, ℂ)} (hu : MemSobolev (r + a - 1) 2 u) :
    sob (r + a) (mulRem χ r u) ≤
      ENNReal.ofReal (commConst r a * wInt ((|a| + |r - 1| + 1) / 2) (𝓕 χ)) *
        sob (r + a - 1) u := by sorry
