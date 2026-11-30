-- Prove2me | Theorems.hex_9c.hex_6b.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjAvoidingForm_constantCoeff_homogeneousComponent_f7b92fda1aa5
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjAvoidingForm_constantCoeff_homogeneousComponent_f7b92fda1aa5
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:25:06.199738+00:00
-- url     : https://prove2.me/theorems/9c6bf273-1fb9-5e08-8005-50cd926c8f47
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Proj Avoiding Form constant Coeff homogeneous Component f7b92fda1aa5: P2 M Ground Theory Heights  Heights Hilbert Samuel Proj Avoiding Form constant
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Proj Avoiding Form constant Coeff homogeneous Component f7b92fda1aa5 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Proj Avoiding Form constant Coeff homogeneous Component f7b92fda1aa5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PProjAvoidingForm.lean#L13-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PProjAvoidingForm.lean#L13-L20

import Mathlib
import Definitions.hex_4a.hex_6c.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsProjAvoidingForm
import Definitions.hex_62.hex_08.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_ExistsHomogeneousComponentNeZero
import Definitions.hex_2e.hex_08.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PRatNoetherFrame
import Definitions.hex_40.hex_18.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PProjAvoidingForm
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ProjAvoidingForm
noncomputable section

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjAvoidingForm_constantCoeff_homogeneousComponent_f7b92fda1aa5 {σ : Type} {G : MvPolynomial σ ℚ} {d : ℕ}
    (hd : 0 < d) : constantCoeff (homogeneousComponent d G) = 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«ProjAvoidingForm».«constantCoeff_homogeneousComponent» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjAvoidingForm_constantCoeff_homogeneousComponent_f7b92fda1aa5
