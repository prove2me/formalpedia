-- Prove2me | Theorems.hex_5a.hex_12.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_fderiv_fderiv_log_apply_d615537c3edd
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_fderiv_fderiv_log_apply_d615537c3edd
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T11:48:45.951864+00:00
-- url     : https://prove2.me/theorems/5a12390a-94b5-574e-a79f-3bce23a61e84
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel fderiv fderiv log apply d615537c3edd: P2 M Ground Theory Heights  Heights Hilbert Samuel fderiv fderiv log apply d615537c3edd
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel fderiv fderiv log apply d615537c3edd construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel fderiv fderiv log apply d615537c3edd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PLeviLogFlat.lean#L30-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PLeviLogFlat.lean#L30-L49

import Mathlib
import Definitions.hex_08.hex_f0.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSectionNormSqLevi
import Definitions.hex_5a.hex_a4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PLeviLogFlat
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
noncomputable section
variable {J : Type} [Fintype J]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_fderiv_fderiv_log_apply_d615537c3edd {F : (J → ℂ) → ℝ} {z : J → ℂ} (hF : ContDiffAt ℝ 2 F z) (hpos : 0 < F z)
    (v : J → ℂ) :
    fderiv ℝ (fderiv ℝ (fun x => Real.log (F x))) z v v =
      fderiv ℝ (fderiv ℝ F) z v v / F z - (fderiv ℝ F z v) ^ 2 / F z ^ 2 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«fderiv_fderiv_log_apply» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_fderiv_fderiv_log_apply_d615537c3edd
