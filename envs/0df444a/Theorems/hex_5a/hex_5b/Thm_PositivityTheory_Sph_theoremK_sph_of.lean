-- Prove2me | Theorems.hex_5a.hex_5b.Thm_PositivityTheory_Sph_theoremK_sph_of
-- name    : PositivityTheory.Sph.theoremK_sph_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:51:24.456077+00:00
-- url     : https://prove2.me/theorems/5a5b6854-11d6-5c2c-aac6-9cd860905d3c
-- title:
--   Sph: theorem K sph of
-- statement:
--   The Sph construction uses the theorem K sph of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/SphericalLattices/TheoremKSphOf.lean#L10-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/SphericalLattices/TheoremKSphOf.lean#L10-L16

import Definitions.hex_3c.hex_93.Def_Development_WeilBound_ThetaLifts_SphericalLattices_SphericalClosure_CloseSph
import Definitions.hex_23.hex_aa.Def_Development_WeilBound_ThetaLifts_Reductions_FiniteClosure_RamifiedMultiplicityOne
import Definitions.hex_25.hex_ca.Def_Development_WeilBound_ThetaLifts_SphericalLattices_ExistsFixedSum
import Definitions.hex_29.hex_7d.Def_Development_WeilBound_ThetaLifts_SphericalLattices_FinInert
import Definitions.hex_90.hex_90.Def_Development_WeilBound_ThetaLifts_SphericalLattices_TheoremKSphOf
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.Sph
open PositivityTheory.ThKR GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels

theorem PositivityTheory.Sph.theoremK_sph_of (h1 : GlobalTheory.Published.BernsteinUnitaryProductIrreducible) (h9 : SiegelCore) (h11 : GlobalTheory.ThK.Dbl.EisBL)
    (h12 : GlobalTheory.ThK.Dbl.SiegelWeilStd) (hS : SphSplit) (hH : HoweInert) (hF : SphFun) :
    ThetaIntegralsAgree ∧ LocalMatching := by sorry
