-- Prove2me | Theorems.hex_d3.hex_e2.Thm_P2M_FunctorialResolution_EmbeddedResolution_PrincipalizationIsoTransport_subscheme__comp_preimageOpens___comp_hom_9a5e14078df8
-- name    : P2M_FunctorialResolution_EmbeddedResolution_PrincipalizationIsoTransport_subscheme__comp_preimageOpens___comp_hom_9a5e14078df8
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T15:11:55.925567+00:00
-- url     : https://prove2.me/theorems/d3e2784f-cb28-58f8-8ae6-09988bdbf2c1
-- title:
--   P2 M Functorial Resolution Embedded Resolution Principalization Iso Transport subscheme  comp preimage Opens   comp hom 9a5e14078df8: P2 M Functorial Resolution Embedded Resolution Principalization Is
-- statement:
--   The P2 M Functorial Resolution Embedded Resolution Principalization Iso Transport subscheme  comp preimage Opens   comp hom 9a5e14078df8 construction uses the P2 M Functorial Resolution Embedded Resolution Principalization Iso Transport subscheme  comp preimage Opens   comp hom 9a5e14078df8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/ResolutionOfSingularities/EmbeddedResolution/IdealPrincipalization/ComapSubschemeIso.lean#L73-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/ResolutionOfSingularities/EmbeddedResolution/IdealPrincipalization/ComapSubschemeIso.lean#L73-L77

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

theorem P2M_FunctorialResolution_EmbeddedResolution_PrincipalizationIsoTransport_subscheme__comp_preimageOpens___comp_hom_9a5e14078df8 {W W' : Scheme.{u}} (e : W' ≅ W) (U : W.Opens)
    (H : U.toScheme.IdealSheafData) :
    (H.comap (preimageOpensIso e U).hom).subschemeι ≫ (preimageOpens e U).ι ≫ e.hom
      = (comapSubschemeIso (preimageOpensIso e U) H).hom ≫ H.subschemeι ≫ U.ι := by sorry

alias «FunctorialResolution».«EmbeddedResolution».«PrincipalizationIsoTransport».«subschemeι_comp_preimageOpens_ι_comp_hom» := P2M_FunctorialResolution_EmbeddedResolution_PrincipalizationIsoTransport_subscheme__comp_preimageOpens___comp_hom_9a5e14078df8
