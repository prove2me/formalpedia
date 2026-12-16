-- Prove2me | Theorems.hex_bf.hex_b2.Thm_GlobalTheory_TwoTorsTr_tr_tr
-- name    : GlobalTheory.TwoTorsTr.tr_tr
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T18:53:41.361438+00:00
-- url     : https://prove2.me/theorems/bfb2d926-e5cb-5c00-a710-9c03a8383b42
-- title:
--   Two Tors Tr: tr tr
-- statement:
--   The Two Tors Tr construction uses the tr tr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSectionPullbackTwoTorsionTranslation.lean#L12-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSectionPullbackTwoTorsionTranslation.lean#L12-L15

import Definitions.hex_e7.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapsAtExpLeB
import Definitions.hex_6f.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UnifPreCharacterGroupIso
import Definitions.hex_c0.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UniformisationTrivialisationsCorrespond
import Definitions.hex_f5.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSectionPullbackTwoTorsionTranslation
import Theorems.hex_f5.hex_62.Thm_GlobalTheory_TwistSplit_tr_tr
import Theorems.hex_bf.hex_f9.Thm_GlobalTheory_ZH_Shift_tr_tr

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
open GlobalTheory GlobalTheory.TwoTorsTr

theorem GlobalTheory.TwoTorsTr.tr_tr {R : Type} [CommRing R] (G : Over (Sp R)) [GrpObj G] [IsCommMonObj G] (a : 𝟙_ (Over (Sp R)) ⟶ G)
    (ha : a ^ 2 = 1) : ((toUnit G ≫ a) * 𝟙 G) ≫ ((toUnit G ≫ a) * 𝟙 G) = 𝟙 G := by sorry
