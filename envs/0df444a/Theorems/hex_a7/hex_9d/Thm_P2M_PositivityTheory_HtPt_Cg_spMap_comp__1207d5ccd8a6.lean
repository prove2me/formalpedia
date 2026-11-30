-- Prove2me | Theorems.hex_a7.hex_9d.Thm_P2M_PositivityTheory_HtPt_Cg_spMap_comp__1207d5ccd8a6
-- name    : P2M_PositivityTheory_HtPt_Cg_spMap_comp__1207d5ccd8a6
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T10:45:21.721183+00:00
-- url     : https://prove2.me/theorems/a79df427-a196-56f4-a3a5-7756e7c2954c
-- title:
--   P2 M Positivity Theory Ht Pt Cg sp Map comp  1207d5ccd8a6: P2 M Positivity Theory Ht Pt Cg sp Map comp  1207d5ccd8a6
-- statement:
--   The P2 M Positivity Theory Ht Pt Cg sp Map comp  1207d5ccd8a6 construction uses the P2 M Positivity Theory Ht Pt Cg sp Map comp  1207d5ccd8a6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/JetOfMono.lean#L17-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/JetOfMono.lean#L17-L20

import Definitions.hex_f5.hex_30.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ToFirst
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_7a.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ExistsPowEqFractionRingOfPderivEqZero
import Definitions.hex_64.hex_70.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_IsLocalRingOfAug
import Definitions.hex_3c.hex_76.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_TjEqZeroIff
import Definitions.hex_f2.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsUnitCharts
import Definitions.hex_09.hex_f4.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_FBIdJet
import Definitions.hex_fc.hex_75.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_JetOfMono
import Theorems.hex_84.hex_95.Thm_GlobalTheory_HolHom_HolAt_comp
import Theorems.hex_25.hex_f7.Thm_GlobalTheory_HolHom_IsDerivAt_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1 GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Cg
open IsLocalRing

theorem P2M_PositivityTheory_HtPt_Cg_spMap_comp__1207d5ccd8a6 {k A B C : Type} [CommRing k] [CommRing A] [CommRing B] [CommRing C] [Algebra k A] [Algebra k B]
    [Algebra k C] (f : A →ₐ[k] B) (g : B →ₐ[k] C) :
    spMap (g : B →+* C) ≫ spMap (f : A →+* B) = spMap (g.comp f : A →+* C) := by sorry

alias «PositivityTheory».«HtPt».«Cg».«spMap_comp'» := P2M_PositivityTheory_HtPt_Cg_spMap_comp__1207d5ccd8a6
