-- Prove2me | Theorems.hex_62.hex_fc.Thm_P2M_FunctorialResolution_EmbeddedResolution_PrincipalizationIsoTransport_preimageOpens___comp_hom_f1bb1018df42
-- name    : P2M_FunctorialResolution_EmbeddedResolution_PrincipalizationIsoTransport_preimageOpens___comp_hom_f1bb1018df42
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T15:11:38.330722+00:00
-- url     : https://prove2.me/theorems/62fccba3-4795-5741-8485-a2f65e8c1e26
-- title:
--   P2 M Functorial Resolution Embedded Resolution Principalization Iso Transport preimage Opens   comp hom f1bb1018df42: P2 M Functorial Resolution Embedded Resolution Principalization Iso Transport prei
-- statement:
--   The P2 M Functorial Resolution Embedded Resolution Principalization Iso Transport preimage Opens   comp hom f1bb1018df42 construction uses the P2 M Functorial Resolution Embedded Resolution Principalization Iso Transport preimage Opens   comp hom f1bb1018df42 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/ResolutionOfSingularities/EmbeddedResolution/IdealPrincipalization/ComapSubschemeIso.lean#L68-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/ResolutionOfSingularities/EmbeddedResolution/IdealPrincipalization/ComapSubschemeIso.lean#L68-L70

import Mathlib
import Definitions.hex_3f.hex_68.Def_Development_ResolutionOfSingularities_Foundations_Blowup_BlowupExistence
import Definitions.hex_59.hex_01.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_StrictNormalCrossings
import Definitions.hex_49.hex_ba.Def_Development_ResolutionOfSingularities_EmbeddedResolution_DerivativeIdeal_IdealSheafOrder
import Definitions.hex_76.hex_09.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_InvarianceUnderIsomorphism
import Definitions.hex_4b.hex_ef.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_PrincipalizationCertificate
import Definitions.hex_4c.hex_d1.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_IsoInvariance
import Definitions.hex_d0.hex_78.Def_Development_ResolutionOfSingularities_Foundations_BlowupUniversalProperty
import Definitions.hex_88.hex_bf.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionOfSingularities
import Definitions.hex_29.hex_13.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_ComapSubschemeIso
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
open FunctorialResolution.EmbeddedResolution.PrincipalizationIsoTransport

theorem P2M_FunctorialResolution_EmbeddedResolution_PrincipalizationIsoTransport_preimageOpens___comp_hom_f1bb1018df42 {X Y : Scheme.{u}} (e : X ≅ Y) (U : Y.Opens) :
    (preimageOpens e U).ι ≫ e.hom = (preimageOpensIso e U).hom ≫ U.ι := by sorry

alias «FunctorialResolution».«EmbeddedResolution».«PrincipalizationIsoTransport».«preimageOpens_ι_comp_hom» := P2M_FunctorialResolution_EmbeddedResolution_PrincipalizationIsoTransport_preimageOpens___comp_hom_f1bb1018df42
