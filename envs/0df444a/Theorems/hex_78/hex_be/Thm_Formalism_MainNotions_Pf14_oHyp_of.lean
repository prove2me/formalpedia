-- Prove2me | Theorems.hex_78.hex_be.Thm_Formalism_MainNotions_Pf14_oHyp_of
-- name    : Formalism.MainNotions.Pf14.oHyp_of
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T13:55:24.645307+00:00
-- url     : https://prove2.me/theorems/78bee223-2c87-59f5-94b9-b85957357959
-- title:
--   Pf14: o Hyp of
-- statement:
--   The Pf14 construction uses the o Hyp of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ScaleEdges/SymbolRealisableIffGeneralRank.lean#L12-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ScaleEdges/SymbolRealisableIffGeneralRank.lean#L12-L29

import Definitions.hex_ad.hex_c4.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_ExistsPolFamilyOfMemGenOfVsDegLe
import Definitions.hex_93.hex_55.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_MultidegreeBoundLeA
import Definitions.hex_9a.hex_05.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_SymbolRealisableIffGeneralRank
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.Pf14
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning Formalism.MainNotions.G.WittFrameLocaliserOrders Formalism.MainNotions.G.symbolGeneratorData

theorem Formalism.MainNotions.Pf14.oHyp_of {p n' : ℕ} [Fact p.Prime] {W Qq O Kf : Type} [CommRing W] [IsDomain W] [IsDiscreteValuationRing W]
    [Field Qq] [Algebra W Qq] [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Kf] [Algebra O Kf]
    {ι : Qq →+* Kf} {σ : Qq ≃+* Qq} {j : W →+* O} {w : O} (h : UnramifiedQuadraticSetting p n' W Qq O Kf ι σ j w)
    (φ : WF p n' ≃+* W) :
    letI : Algebra (WF p n') O := algOfIdent j φ
    OHyp p n' O (dvrOfStd h) := by sorry
