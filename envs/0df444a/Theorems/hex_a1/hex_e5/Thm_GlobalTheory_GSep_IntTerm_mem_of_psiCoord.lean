-- Prove2me | Theorems.hex_a1.hex_e5.Thm_GlobalTheory_GSep_IntTerm_mem_of_psiCoord
-- name    : GlobalTheory.GSep.IntTerm.mem_of_psiCoord
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-18T02:55:53.605487+00:00
-- url     : https://prove2.me/theorems/a1e59188-a7fa-5f11-88db-1d27723e561e
-- title:
--   Int Term: mem of psi Coord
-- statement:
--   The Int Term construction uses the mem of psi Coord property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaMemberExistsIntegralTermsUnitShift.lean#L32-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaMemberExistsIntegralTermsUnitShift.lean#L32-L40

import Mathlib
import Definitions.hex_31.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasTraitsOnOfHasTraitsP
import Definitions.hex_61.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsActIffIsDiagEnd
import Definitions.hex_7b.hex_04.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_FinalTheorems
import Definitions.hex_aa.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsTheta
import Definitions.hex_72.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemDividingLabelsIffClassZeroStatement
import Definitions.hex_89.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPointsFramesThetaSectionMemberStatement
import Definitions.hex_59.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GeometricTorsionPointMemberHasLabelStatement
import Definitions.hex_76.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelIsUnitDividingThetaConstantNeZeroDvdStatement
import Definitions.hex_81.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalTorsionPointLiftSectionTorusExtensionStatement
import Definitions.hex_71.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SectionValueIntegralPointEqAdicSumTermsStatement
import Definitions.hex_b8.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTorsionFrameEqConstMulIntegralGeneratorStatement
import Definitions.hex_b6.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DegreeOneTermEqConstMulPsiMulThetaStatement
import Definitions.hex_bf.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTorsionTranslateThetaSectionUnitStatement
import Definitions.hex_dc.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionSectionsExhaustOfGenericGeometricStatement
import Definitions.hex_68.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GeometricTorsionPointAbelianPartLiesUnderClassZeStatement
import Definitions.hex_16.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdicSumFractionFieldEqMulIntegralCongrStatement
import Definitions.hex_b2.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaMemberExistsIntegralTermsUnitShift
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.PolDeg
open scoped CategoryTheory.Obj
open ReciprocityTheory.AnForm.R GlobalTheory.ZH GlobalTheory.Poinc GlobalTheory.Poinc.Sep
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT ReciprocityTheory.ChartRestriction.G.DVR
open GlobalTheory.Poinc.IntTerm
open GlobalTheory GlobalTheory.GSep GlobalTheory.GSep.IntTerm

theorem GlobalTheory.GSep.IntTerm.mem_of_psiCoord {V : Type} [CommRing V] [IsDomain V] {I : Ideal V} (D : DegData V I) {χ : D.toPre.X} (hχ : χ ≠ 0)
    {r : V} (h : Formalism.L2.Pj.PsiCoord D.toPre χ r) : r ∈ I := by sorry
