-- Prove2me | Theorems.hex_52.hex_5d.Thm_P2M_FunctorialResolution_EmbeddedResolution_ker_preimage___comp_eq_strictTransform_of_isClopen_6b8a06e1a43c
-- name    : P2M_FunctorialResolution_EmbeddedResolution_ker_preimage___comp_eq_strictTransform_of_isClopen_6b8a06e1a43c
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T19:21:26.494964+00:00
-- url     : https://prove2.me/theorems/525d7aa8-9ffb-5ef1-8210-7db7605095a1
-- title:
--   P2 M Functorial Resolution Embedded Resolution ker preimage   comp eq strict Transform of is Clopen 6b8a06e1a43c: P2 M Functorial Resolution Embedded Resolution ker preimage   comp eq strict Transform
-- statement:
--   The P2 M Functorial Resolution Embedded Resolution ker preimage   comp eq strict Transform of is Clopen 6b8a06e1a43c construction uses the P2 M Functorial Resolution Embedded Resolution ker preimage   comp eq strict Transform of is Clopen 6b8a06e1a43c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/ResolutionOfSingularities/EmbeddedResolution/IdealPrincipalization/DivisorReduction/ClopenStrictTransform.lean#L225-L261
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/ResolutionOfSingularities/EmbeddedResolution/IdealPrincipalization/DivisorReduction/ClopenStrictTransform.lean#L225-L261

import Mathlib
import Definitions.hex_83.hex_52.Def_Development_ResolutionOfSingularities_Foundations_Blowup_BlowupCoproduct
import Definitions.hex_3f.hex_68.Def_Development_ResolutionOfSingularities_Foundations_Blowup_BlowupExistence
import Definitions.hex_f8.hex_36.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IteratedBlowups_Saturation
import Definitions.hex_f3.hex_6f.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IteratedBlowups_BlowupSequenceRelations
import Definitions.hex_be.hex_8d.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IteratedBlowups_StrictTransform
import Definitions.hex_95.hex_22.Def_Development_ResolutionOfSingularities_Foundations_Blowup_StrictTransform
import Definitions.hex_13.hex_25.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrictTransformCharts_BlowupChartComputations
import Definitions.hex_28.hex_c7.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrictTransformCharts_StrictTransformSubscheme
import Definitions.hex_59.hex_01.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_StrictNormalCrossings
import Definitions.hex_cb.hex_22.Def_Development_ResolutionOfSingularities_EmbeddedResolution_AlgebraicPreliminaries_ClopenSubscheme
import Definitions.hex_05.hex_63.Def_Development_ResolutionOfSingularities_Foundations_Schemes_IdealSheafData
import Definitions.hex_16.hex_6c.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_OrderReductionProperties
import Definitions.hex_7a.hex_03.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_DivisorReduction_AmbientCenterImage
import Definitions.hex_bb.hex_e2.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_DivisorReduction_ClopenStrictTransform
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
open FunctorialResolution FunctorialResolution.EmbeddedResolution

theorem P2M_FunctorialResolution_EmbeddedResolution_ker_preimage___comp_eq_strictTransform_of_isClopen_6b8a06e1a43c {S Y S₁ Y₁ : Scheme.{u}} [IsLocallyNoetherian Y₁]
    (ι : S ⟶ Y) [IsClosedImmersion ι] (ι₁ : S₁ ⟶ Y₁) [IsClosedImmersion ι₁]
    (g : S₁ ⟶ S) (f : Y₁ ⟶ Y) (hsq : ι₁ ≫ f = g ≫ ι)
    (Z : Y.IdealSheafData) (U : S.Opens) (hU : IsClosed (U : Set S))
    (hker : Scheme.Hom.ker ι₁ = Blowup.strictTransform f Z (Scheme.Hom.ker ι)) :
    Scheme.Hom.ker ((g ⁻¹ᵁ U).ι ≫ ι₁)
      = Blowup.strictTransform f Z (Scheme.Hom.ker (U.ι ≫ ι)) := by sorry

alias «FunctorialResolution».«EmbeddedResolution».«ker_preimage_ι_comp_eq_strictTransform_of_isClopen» := P2M_FunctorialResolution_EmbeddedResolution_ker_preimage___comp_eq_strictTransform_of_isClopen_6b8a06e1a43c
