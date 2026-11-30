-- Prove2me | Theorems.hex_cd.hex_c1.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_DehomCharpolyForms_isHomogeneous_homog_fcb27c3f2d8e
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_DehomCharpolyForms_isHomogeneous_homog_fcb27c3f2d8e
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T09:12:02.298196+00:00
-- url     : https://prove2.me/theorems/cdc17f77-b526-5266-aa51-7472ccb2704a
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Dehom Charpoly Forms is Homogeneous homog fcb27c3f2d8e: P2 M Ground Theory Heights  Heights Hilbert Samuel Dehom Charpoly Forms is Homogeneous homog
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Dehom Charpoly Forms is Homogeneous homog fcb27c3f2d8e construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Dehom Charpoly Forms is Homogeneous homog fcb27c3f2d8e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PDehomCharpolyForms.lean#L26-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PDehomCharpolyForms.lean#L26-L31

import Mathlib
import Definitions.hex_0e.hex_19.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsDehomCharpolyForms
import Definitions.hex_aa.hex_77.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PPullFormsGeneric
import Definitions.hex_ba.hex_4e.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PDehomCharpolyForms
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
open MvPolynomial
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.DehomCharpolyForms

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_DehomCharpolyForms_isHomogeneous_homog_fcb27c3f2d8e {D : ℕ} (k : Fin (D + 1)) (N : ℕ) (G : MvPolynomial (Fin (D + 1)) ℚ) :
    (homog k N G).IsHomogeneous N := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«DehomCharpolyForms».«isHomogeneous_homog» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_DehomCharpolyForms_isHomogeneous_homog_fcb27c3f2d8e
