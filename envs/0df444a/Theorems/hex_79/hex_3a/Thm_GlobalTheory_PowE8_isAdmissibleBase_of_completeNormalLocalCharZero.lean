-- Prove2me | Theorems.hex_79.hex_3a.Thm_GlobalTheory_PowE8_isAdmissibleBase_of_completeNormalLocalCharZero
-- name    : GlobalTheory.PowE8.isAdmissibleBase_of_completeNormalLocalCharZero
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-17T22:42:09.397476+00:00
-- url     : https://prove2.me/theorems/793ad86a-5b44-5244-876d-c8fc9c752aca
-- title:
--   Pow E8: is Admissible Base of complete Normal Local Char Zero
-- statement:
--   The Pow E8 construction uses the is Admissible Base of complete Normal Local Char Zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UniformizationEighthPowerExists.lean#L27-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UniformizationEighthPowerExists.lean#L27-L31

import Mathlib
import Definitions.hex_5f.hex_d4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsChartMember
import Definitions.hex_7b.hex_04.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_FinalTheorems
import Definitions.hex_bc.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_E8LB
import Definitions.hex_13.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsUniformisationCompleteLocalDomainPrime
import Definitions.hex_83.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_EgaHolds
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Definitions.hex_fe.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_Laws3
import Definitions.hex_79.hex_26.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UniformisationTotalClosed
import Definitions.hex_9d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_NonemptyTorusExtensionOfIsPowGrp
import Definitions.hex_31.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CubicalStructureE8PowerStatement
import Definitions.hex_c8.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_E8PowerBundleHypothesisStatement
import Definitions.hex_49.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitExtensionModuloIdealEighthPowerStatement
import Definitions.hex_77.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisedSemiAbelianSplitModMaximalIdealStatement
import Definitions.hex_a3.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_E8MumfordBundlePowerSectionNonvanishingClosedFibStatement
import Definitions.hex_c0.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericEighthPowerUniformisedIsPolarisedStatement
import Definitions.hex_bb.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformizationEighthPowerExists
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
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.PolDeg
open scoped CategoryTheory.Obj
open ReciprocityTheory.AnForm.R GlobalTheory.ZH GlobalTheory.Poinc GlobalTheory.Poinc.Sep
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.PowE8

theorem GlobalTheory.PowE8.isAdmissibleBase_of_completeNormalLocalCharZero (V₁ : Type) [CommRing V₁] [IsDomain V₁] [IsLocalRing V₁] (h : IsCN V₁) :
    GlobalTheory.LN.admitted V₁ (maximalIdeal V₁) := by sorry
