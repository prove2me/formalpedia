-- Prove2me | Theorems.hex_c4.hex_06.Thm_P2M_FunctorialResolution_EmbeddedResolution_strictTransform_comp___72da84b15d75
-- name    : P2M_FunctorialResolution_EmbeddedResolution_strictTransform_comp___72da84b15d75
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T07:35:38.646619+00:00
-- url     : https://prove2.me/theorems/c4063c2b-f38a-42cb-b131-48e8ef46dbef
-- title:
--   P2 M Functorial Resolution Embedded Resolution strict Transform comp   72da84b15d75: P2 M Functorial Resolution Embedded Resolution strict Transform comp   72da84b15d75
-- statement:
--   The P2 M Functorial Resolution Embedded Resolution strict Transform comp   72da84b15d75 construction uses the P2 M Functorial Resolution Embedded Resolution strict Transform comp   72da84b15d75 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/ResolutionOfSingularities/EmbeddedResolution/IteratedBlowups/Saturation.lean#L557-L563
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/ResolutionOfSingularities/EmbeddedResolution/IteratedBlowups/Saturation.lean#L557-L563

import Mathlib
import Definitions.hex_08.hex_c9.Def_Development_ResolutionOfSingularities_Foundations_Blowup_BlowupProperties
import Definitions.hex_4d.hex_55.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IteratedBlowups_ClopenRestriction
import Definitions.hex_be.hex_8d.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IteratedBlowups_StrictTransform
import Definitions.hex_95.hex_22.Def_Development_ResolutionOfSingularities_Foundations_Blowup_StrictTransform
import Definitions.hex_59.hex_01.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_StrictNormalCrossings
import Definitions.hex_05.hex_63.Def_Development_ResolutionOfSingularities_Foundations_Schemes_IdealSheafData
import Definitions.hex_d0.hex_78.Def_Development_ResolutionOfSingularities_Foundations_BlowupUniversalProperty
import Definitions.hex_88.hex_bf.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionOfSingularities
import Definitions.hex_f8.hex_36.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IteratedBlowups_Saturation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
universe u
open CategoryTheory AlgebraicGeometry TopologicalSpace
noncomputable section
open FunctorialResolution FunctorialResolution.EmbeddedResolution

theorem P2M_FunctorialResolution_EmbeddedResolution_strictTransform_comp___72da84b15d75 {X V' : Scheme.{u}} (U : X.Opens) (g : V' ⟶ U.toScheme)
    (Z D : X.IdealSheafData) :
    Blowup.strictTransform (g ≫ U.ι) Z D = Blowup.strictTransform g (restrictIdeal Z U) (restrictIdeal D U) := by sorry

alias «FunctorialResolution».«EmbeddedResolution».«strictTransform_comp_ι» := P2M_FunctorialResolution_EmbeddedResolution_strictTransform_comp___72da84b15d75
