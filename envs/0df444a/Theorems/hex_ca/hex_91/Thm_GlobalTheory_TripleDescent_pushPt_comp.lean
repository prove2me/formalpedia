-- Prove2me | Theorems.hex_ca.hex_91.Thm_GlobalTheory_TripleDescent_pushPt_comp
-- name    : GlobalTheory.TripleDescent.pushPt_comp
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T20:42:10.934678+00:00
-- url     : https://prove2.me/theorems/ca919c30-004c-576f-8375-354ab6962d78
-- title:
--   Triple Descent: push Pt comp
-- statement:
--   The Triple Descent construction uses the push Pt comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/ExistsAbelianTripleDescentGaloisCover.lean#L67-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/ExistsAbelianTripleDescentGaloisCover.lean#L67-L71

import Mathlib
import Definitions.hex_bc.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_IsGaloisCover
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_30.hex_c8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbelianSchemeGerms
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_ec.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IsAbelianSchemeAndExtendOfGenericHoms
import Definitions.hex_6a.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsPrimitiveNormalisation
import Definitions.hex_d4.hex_79.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ClsLinCombSingle
import Definitions.hex_f5.hex_83.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsLinearisation
import Definitions.hex_ed.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_EqOneOfSurjectiveAppTopOfSection
import Definitions.hex_eb.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsQProjOverCompOfIsFiniteNoetherianBase
import Definitions.hex_b8.hex_27.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_GaloisCoverDescentAndCartesianSquares
import Definitions.hex_5d.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsDescentLinearisedLineBundleGaloisCoverStatement
import Definitions.hex_16.hex_29.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsGenOfRigidifiedFaithfullyFlatDescentStatement
import Definitions.hex_88.hex_61.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsProperAndExistsIsAmpleLB
import Definitions.hex_17.hex_91.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_AbelianSchemeDescendsGaloisCoverStatement
import Definitions.hex_5c.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_RelAmpleKTrivOfFiniteEtaleCover
import Definitions.hex_b0.hex_09.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsAbelianTripleDescentGaloisCover
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory.ZM
noncomputable section
open GlobalTheory GlobalTheory.TripleDescent
open GlobalTheory.CechPic
variable {S S' : Scheme.{0}} {A : Over S} [GrpObj A] {B : Over S'} [GrpObj B] {j : S' ⟶ S} {φ : B.left ⟶ A.left}

theorem GlobalTheory.TripleDescent.pushPt_comp (h : IsGrpPullback B A j φ) {T : Over S'} (x : T ⟶ B) {a : A ⟶ A} {a' : B ⟶ B}
    (ha : a'.left ≫ φ = φ ≫ a.left) : pushPt h.1.w (x ≫ a') = pushPt h.1.w x ≫ a := by sorry
