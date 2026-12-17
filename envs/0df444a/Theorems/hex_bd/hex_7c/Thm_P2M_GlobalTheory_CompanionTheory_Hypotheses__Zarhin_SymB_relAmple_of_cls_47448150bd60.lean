-- Prove2me | Theorems.hex_bd.hex_7c.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__Zarhin_SymB_relAmple_of_cls_47448150bd60
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__Zarhin_SymB_relAmple_of_cls_47448150bd60
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T06:26:55.624557+00:00
-- url     : https://prove2.me/theorems/bd7c415a-31f1-5336-bb32-c3158636d6eb
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Zarhin Sym B rel Ample of cls 47448150bd60: P2 M Global Theory Companion Theory Hypotheses  Zarhin Sym B rel Ample of cls 47448150bd60
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Zarhin Sym B rel Ample of cls 47448150bd60 construction uses the P2 M Global Theory Companion Theory Hypotheses  Zarhin Sym B rel Ample of cls 47448150bd60 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/RelAmpleOfCls.lean#L252-L256
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/RelAmpleOfCls.lean#L252-L256

import Mathlib
import Definitions.hex_7b.hex_09.Def_Development_AutomorphicSpectrum_Statements_AlgebraStatements_IsPolarisationOfRelAmple
import Definitions.hex_81.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NearIsIsoOfIsProperOfFinitePresentation
import Definitions.hex_3f.hex_62.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_RelAmpleOfFibres
import Definitions.hex_1e.hex_11.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_GeneratorExtendsFromGenericFibreValuationRing
import Definitions.hex_c7.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSmulSecNonzeroOnSpecialFibre
import Definitions.hex_5a.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SiegelExtensionOverDvr
import Definitions.hex_3e.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSymTranslate
import Definitions.hex_6b.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllUniformizationLawsHold
import Definitions.hex_93.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCompletionPointClosedPointMemOfSmooth
import Definitions.hex_5b.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_StrictModelTranslatesTwistCompatible
import Definitions.hex_58.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_RigidifiedSymDescendToSubring
import Definitions.hex_a4.hex_9c.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ValuationIntegersRankOneStatement
import Definitions.hex_7e.hex_36.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_HenselianAlgClosedResidueStatement
import Definitions.hex_61.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_GenericPointOpenImmersionStatement
import Definitions.hex_0b.hex_56.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_SectionThroughClosedPointStatement
import Definitions.hex_b4.hex_bd.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_PicardMayerVietorisExtendStatement
import Definitions.hex_c8.hex_46.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_PicardGenericFibreInjectiveStatement
import Definitions.hex_6a.hex_2c.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_PicardGenericTrivialNearSpecialStatement
import Definitions.hex_6f.hex_91.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_RelAmpleOfSamePolarizationStatement
import Definitions.hex_95.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_RelAmpleOfCls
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
open CategoryTheory AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj CategoryTheory.MonObj
open GlobalTheory.CechPic GlobalTheory.AbDual
open GlobalTheory.IndefiniteRowSideFullHecke.ZeroSectionBase (IsPrincipalPol sqToBase)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.Zarhin GlobalTheory.CompanionTheory.Hypotheses₂.Zarhin.SymB

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__Zarhin_SymB_relAmple_of_cls_47448150bd60 {K : Type} [CommRing K] (B : Over (Sp K)) {M N : LB B.left} (hM : M.IsLB) (hN : N.IsLB)
    (e : cls M hM = cls N hN) (h : Out.RelAmple B N) : Out.RelAmple B M := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«Zarhin».«SymB».«relAmple_of_cls» := P2M_GlobalTheory_CompanionTheory_Hypotheses__Zarhin_SymB_relAmple_of_cls_47448150bd60
