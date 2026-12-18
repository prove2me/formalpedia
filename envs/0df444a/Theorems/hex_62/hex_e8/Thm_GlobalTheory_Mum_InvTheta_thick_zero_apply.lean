-- Prove2me | Theorems.hex_62.hex_e8.Thm_GlobalTheory_Mum_InvTheta_thick_zero_apply
-- name    : GlobalTheory.Mum.InvTheta.thick_zero_apply
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-17T23:18:58.222323+00:00
-- url     : https://prove2.me/theorems/62e8cea1-4888-51ec-b53e-2af6794ca7e7
-- title:
--   Inv Theta: thick zero apply
-- statement:
--   The Inv Theta construction uses the thick zero apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCarriedSectionNonzeroClosedFibre.lean#L133-L139
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCarriedSectionNonzeroClosedFibre.lean#L133-L139

import Mathlib
import Definitions.hex_44.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecCarried
import Definitions.hex_81.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AppEqZeroOfSval
import Definitions.hex_59.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SectionNonzeroOfExpansionModMaximalIdeal
import Definitions.hex_3a.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsExpandsAtOfAdmissibleBase
import Definitions.hex_df.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteExtensionUniformisationOfTraitUnif
import Definitions.hex_19.hex_13.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_GmMulEqOfResMulEq
import Definitions.hex_d1.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExpandsGTransport
import Definitions.hex_67.hex_be.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IntegralSectionsCorrespond
import Definitions.hex_71.hex_ed.Def_Development_AbelianVarietyTheory_Counterexamples_JetSurvey_NotIsThetaOfNonunit
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Definitions.hex_13.hex_90.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ThetaArc
import Definitions.hex_13.hex_47.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsoUniqueOfRig
import Definitions.hex_91.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCarriedSectionNonzeroClosedFibre
import Theorems.hex_86.hex_2e.Thm_GlobalTheory_HermLB_IsArithHeight_closedPoint
import Theorems.hex_de.hex_65.Thm_GlobalTheory_KS_AdjDlog_thick
import Theorems.hex_17.hex_8c.Thm_GlobalTheory_KS_InvHom_thick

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
noncomputable section
open GlobalTheory GlobalTheory.Mum GlobalTheory.Mum.InvTheta
open GlobalTheory.FamFieldPull

theorem GlobalTheory.Mum.InvTheta.thick_zero_apply {R : Type} [CommRing R] [IsLocalRing R]
    (p : Spec (CommRingCat.of (R ⧸ maximalIdeal R ^ (0 + 1)))) : thick R (maximalIdeal R) 0 p = closedPoint R := by sorry
