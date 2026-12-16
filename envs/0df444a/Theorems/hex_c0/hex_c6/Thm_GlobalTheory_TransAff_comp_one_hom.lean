-- Prove2me | Theorems.hex_c0.hex_c6.Thm_GlobalTheory_TransAff_comp_one_hom
-- name    : GlobalTheory.TransAff.comp_one_hom
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T17:53:11.920987+00:00
-- url     : https://prove2.me/theorems/c0c677be-e4f7-5b85-a66b-5702b12d1300
-- title:
--   Trans Aff: comp one hom
-- statement:
--   The Trans Aff construction uses the comp one hom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsAffineOpenPreimageTranslatesSeparatedGrp.lean#L16-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsAffineOpenPreimageTranslatesSeparatedGrp.lean#L16-L18

import Definitions.hex_94.hex_66.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SubsetSpanBy
import Definitions.hex_c2.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAffineOpenPreimageTranslatesSeparatedGrp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Cartier GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef
open scoped CategoryTheory.Obj
open GlobalTheory.Desc
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.TransAff

theorem GlobalTheory.TransAff.comp_one_hom {R' : Type} [CommRing R'] {G' T T' : Over (Sp R')} [GrpObj G'] (x : T' ⟶ T) :
    x ≫ (1 : T ⟶ G') = 1 := by sorry
