-- Prove2me | Theorems.hex_62.hex_88.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_LeviHolPerturb_deriv_deriv_mul_f6649563c540
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_LeviHolPerturb_deriv_deriv_mul_f6649563c540
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T11:55:44.384202+00:00
-- url     : https://prove2.me/theorems/6288d546-04bc-5418-baff-f38bbc2cd62a
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Levi Hol Perturb deriv deriv mul f6649563c540: P2 M Ground Theory Heights  Heights Hilbert Samuel Levi Hol Perturb deriv deriv mul f6649563c540
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Levi Hol Perturb deriv deriv mul f6649563c540 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Levi Hol Perturb deriv deriv mul f6649563c540 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PLeviHolPerturb.lean#L26-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PLeviHolPerturb.lean#L26-L36

import Mathlib
import Definitions.hex_08.hex_f0.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSectionNormSqLevi
import Definitions.hex_a0.hex_80.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PLeviHolPerturb
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open ReciprocityTheory.ChartRestriction.G.Geo Filter Topology
open scoped ContDiff
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.LeviHolPerturb
variable {J : Type} [Fintype J]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_LeviHolPerturb_deriv_deriv_mul_f6649563c540 {f g : ℝ → ℝ} (hf : ContDiffAt ℝ 2 f 0) (hg : ContDiffAt ℝ 2 g 0) :
    deriv (deriv fun t => f t * g t) 0 =
      deriv (deriv f) 0 * g 0 + 2 * (deriv f 0 * deriv g 0) + f 0 * deriv (deriv g) 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«LeviHolPerturb».«deriv_deriv_mul» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_LeviHolPerturb_deriv_deriv_mul_f6649563c540
