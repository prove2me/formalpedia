-- Prove2me | Theorems.hex_8d.hex_20.Thm_P2M_FubiniStudyChowHeightFormula__Hdr_rank_quot_6924ce07c415
-- name    : P2M_FubiniStudyChowHeightFormula__Hdr_rank_quot_6924ce07c415
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T13:58:08.6028+00:00
-- url     : https://prove2.me/theorems/8d206abe-7872-4f6c-abd8-08a92116bfe3
-- title:
--   P2 M Fubini Study Chow Height Formula  Hdr rank quot 6924ce07c415: P2 M Fubini Study Chow Height Formula  Hdr rank quot 6924ce07c415
-- statement:
--   The P2 M Fubini Study Chow Height Formula  Hdr rank quot 6924ce07c415 construction uses the P2 M Fubini Study Chow Height Formula  Hdr rank quot 6924ce07c415 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AbelianHeightsDuality/AbelianHodgeDeRham/Bridge.lean#L20-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AbelianHeightsDuality/AbelianHodgeDeRham/Bridge.lean#L20-L29

import Mathlib
import Definitions.hex_d9.hex_02.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbelianHodgeDeRham_0e03413a4fcf6a02
import Definitions.hex_7e.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AffinePairRestrictionInjectiveFirstCohomology
import Definitions.hex_be.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsAbelianSchemeOfIsGrpPullback
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_19.hex_ec.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_AbelianHodgeDeRham_AbelianDeRhamPage
import Definitions.hex_3e.hex_19.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_AbelianHodgeDeRham_Bridge
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TensorProduct Opposite KaehlerDifferential
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open FubiniStudyChowHeightFormula₂ FubiniStudyChowHeightFormula₂.Hdr

theorem P2M_FubiniStudyChowHeightFormula__Hdr_rank_quot_6924ce07c415 {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] (F : Submodule R M) {m n : ℕ}
    (hM : IsVBRank R M (m + n)) (hF : IsSubbundle F m) (p : PrimeSpectrum R) :
    Module.rankAtStalk (M ⧸ F) p = n := by sorry

alias «FubiniStudyChowHeightFormula₂».«Hdr».«rank_quot» := P2M_FubiniStudyChowHeightFormula__Hdr_rank_quot_6924ce07c415
