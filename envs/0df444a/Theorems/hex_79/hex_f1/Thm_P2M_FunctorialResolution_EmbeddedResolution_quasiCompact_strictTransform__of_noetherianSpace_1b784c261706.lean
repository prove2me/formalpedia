-- Prove2me | Theorems.hex_79.hex_f1.Thm_P2M_FunctorialResolution_EmbeddedResolution_quasiCompact_strictTransform__of_noetherianSpace_1b784c261706
-- name    : P2M_FunctorialResolution_EmbeddedResolution_quasiCompact_strictTransform__of_noetherianSpace_1b784c261706
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T11:19:33.045758+00:00
-- url     : https://prove2.me/theorems/79f190f1-295f-5364-bb00-b981fddb629f
-- title:
--   P2 M Functorial Resolution Embedded Resolution quasi Compact strict Transform  of noetherian Space 1b784c261706: P2 M Functorial Resolution Embedded Resolution quasi Compact strict Transform  of noeth
-- statement:
--   The P2 M Functorial Resolution Embedded Resolution quasi Compact strict Transform  of noetherian Space 1b784c261706 construction uses the P2 M Functorial Resolution Embedded Resolution quasi Compact strict Transform  of noetherian Space 1b784c261706 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/ResolutionOfSingularities/EmbeddedResolution/IteratedBlowups/Saturation.lean#L616-L620
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/ResolutionOfSingularities/EmbeddedResolution/IteratedBlowups/Saturation.lean#L616-L620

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

theorem P2M_FunctorialResolution_EmbeddedResolution_quasiCompact_strictTransform__of_noetherianSpace_1b784c261706 {X X₁ : Scheme.{u}}
    [NoetherianSpace X₁] (π : X₁ ⟶ X) (Z D : X.IdealSheafData) :
    QuasiCompact (strictTransformι π Z D) := by sorry

alias «FunctorialResolution».«EmbeddedResolution».«quasiCompact_strictTransformι_of_noetherianSpace» := P2M_FunctorialResolution_EmbeddedResolution_quasiCompact_strictTransform__of_noetherianSpace_1b784c261706
