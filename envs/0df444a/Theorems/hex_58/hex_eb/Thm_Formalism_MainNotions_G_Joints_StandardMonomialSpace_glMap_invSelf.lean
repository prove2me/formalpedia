-- Prove2me | Theorems.hex_58.hex_eb.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_glMap_invSelf
-- name    : Formalism.MainNotions.G.Joints.StandardMonomialSpace.glMap_invSelf
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T19:42:55.077894+00:00
-- url     : https://prove2.me/theorems/58eb6400-c58f-5024-aacb-54af6e89930d
-- title:
--   Standard Monomial Space: gl Map inv Self
-- statement:
--   The Standard Monomial Space construction uses the gl Map inv Self property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ValuationLowestDegreeMapFractionField.lean#L41-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ValuationLowestDegreeMapFractionField.lean#L41-L55

import Definitions.hex_32.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeRename
import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_ef.hex_5e.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeMapFractionField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Joints Formalism.MainNotions.G.Joints.StandardMonomialSpace
open Formalism.MainNotions.G
variable {R R' : Type} [CommRing R] [CommRing R']

theorem Formalism.MainNotions.G.Joints.StandardMonomialSpace.glMap_invSelf (f : R →+* R') (n : ℕ) :
    glMap f n (IsLocalization.Away.invSelf (genMat R n).det) = IsLocalization.Away.invSelf (genMat R' n).det := by sorry
