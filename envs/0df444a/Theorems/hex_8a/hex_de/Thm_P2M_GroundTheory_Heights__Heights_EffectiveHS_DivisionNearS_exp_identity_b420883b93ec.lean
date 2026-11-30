-- Prove2me | Theorems.hex_8a.hex_de.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_DivisionNearS_exp_identity_b420883b93ec
-- name    : P2M_GroundTheory_Heights__Heights_EffectiveHS_DivisionNearS_exp_identity_b420883b93ec
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T12:09:10.188315+00:00
-- url     : https://prove2.me/theorems/8ade1e44-d96e-5532-82b2-61c13ba56c31
-- title:
--   P2 M Ground Theory Heights  Heights Effective HS Division Near S exp identity b420883b93ec: P2 M Ground Theory Heights  Heights Effective HS Division Near S exp identity b420883b93ec
-- statement:
--   The P2 M Ground Theory Heights  Heights Effective HS Division Near S exp identity b420883b93ec construction uses the P2 M Ground Theory Heights  Heights Effective HS Division Near S exp identity b420883b93ec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PDivisionNearSDensity.lean#L17-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PDivisionNearSDensity.lean#L17-L28

import Mathlib
import Definitions.hex_0a.hex_4b.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PDivisionNearSChart
import Definitions.hex_f3.hex_c6.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PDivisionNearSDensity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.EffectiveHS
open MeasureTheory Set Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
  GroundTheory.Heights₂.Heights.HilbertSamuel
open scoped ENNReal
noncomputable section
open GroundTheory.Heights₂.Heights.EffectiveHS.DivisionNearS
variable {D : ℕ}

theorem P2M_GroundTheory_Heights__Heights_EffectiveHS_DivisionNearS_exp_identity_b420883b93ec (T : ℕ) (t G g₂ E φc : ℝ) (hG : 0 < G) (hg₂ : 0 < g₂) :
    g₂ * G ^ (D + T) * G ^ (-(t + 1)) *
        Real.exp (-(φc + Real.log g₂ + (D : ℝ) * Real.log G +
          ((T : ℝ) - 1 - t) * (Real.log G + Real.log E))) =
      Real.exp (-(φc + ((T : ℝ) - 1 - t) * Real.log E)) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«EffectiveHS».«DivisionNearS».«exp_identity» := P2M_GroundTheory_Heights__Heights_EffectiveHS_DivisionNearS_exp_identity_b420883b93ec
