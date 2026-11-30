-- Prove2me | Theorems.hex_89.hex_b4.Thm_P2M_FunctorialResolution_EmbeddedResolution_saturation_eq_ker_saturation__00f3af574bae
-- name    : P2M_FunctorialResolution_EmbeddedResolution_saturation_eq_ker_saturation__00f3af574bae
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T15:04:23.851272+00:00
-- url     : https://prove2.me/theorems/89b4f878-6e6a-46b1-9367-33e0348a866d
-- title:
--   P2 M Functorial Resolution Embedded Resolution saturation eq ker saturation  00f3af574bae: P2 M Functorial Resolution Embedded Resolution saturation eq ker saturation  00f3af574bae
-- statement:
--   The P2 M Functorial Resolution Embedded Resolution saturation eq ker saturation  00f3af574bae construction uses the P2 M Functorial Resolution Embedded Resolution saturation eq ker saturation  00f3af574bae property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/ResolutionOfSingularities/EmbeddedResolution/IteratedBlowups/Saturation.lean#L35-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/ResolutionOfSingularities/EmbeddedResolution/IteratedBlowups/Saturation.lean#L35-L36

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

theorem P2M_FunctorialResolution_EmbeddedResolution_saturation_eq_ker_saturation__00f3af574bae {Y : Scheme.{u}} (F T : Y.IdealSheafData) :
    saturation F T = (saturationι F T).ker := by sorry

alias «FunctorialResolution».«EmbeddedResolution».«saturation_eq_ker_saturationι» := P2M_FunctorialResolution_EmbeddedResolution_saturation_eq_ker_saturation__00f3af574bae
