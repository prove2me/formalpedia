-- Prove2me | Theorems.hex_4d.hex_40.Thm_GlobalTheory_QuotGlue_lbIso_of_cover
-- name    : GlobalTheory.QuotGlue.lbIso_of_cover
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T10:44:50.061435+00:00
-- url     : https://prove2.me/theorems/4d40f464-782f-5337-a30a-23ab7e4e2d62
-- title:
--   Quot Glue: lb Iso of cover
-- statement:
--   The Quot Glue construction uses the lb Iso of cover property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/HeckeQuotientOfOpenCoverReducedBase.lean#L137-L157
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/HeckeQuotientOfOpenCoverReducedBase.lean#L137-L157

import Mathlib
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_bd.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_KerScheme
import Definitions.hex_26.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsIsogOfSurjectiveBaseChange
import Definitions.hex_50.hex_23.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsIsogenyPullbackHeckeModuliObject
import Definitions.hex_47.hex_53.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_RangeOfIsPullback
import Definitions.hex_97.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_HeckeQuotientClassifyingMapIsogenyUniqueStatement
import Definitions.hex_a3.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ObjPull
import Definitions.hex_e5.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSabCancel
import Definitions.hex_a3.hex_64.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_HeckeQuotientOfOpenCoverReducedBase
import Theorems.hex_d7.hex_12.Thm_GlobalTheory_HkFam_KerSet_pull
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA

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
open scoped CategoryTheory.Obj
open GlobalTheory.HkFam
noncomputable section
open GlobalTheory GlobalTheory.QuotGlue

theorem GlobalTheory.QuotGlue.lbIso_of_cover {I : Type} {S : Scheme.{0}} {V X' : I → Scheme.{0}} [IsReduced S] (A : Over S) [GrpObj A]
    [IsCommMonObj A] (M : LB A.left) (hA : IsAbelianScheme A) (hM : M.IsLB) (ha : Out.RelAmple A M)
    {f : ∀ i, V i ⟶ S} (hc : ∀ x, ∃ i y, f i y = x)
    {φ : ∀ i, X' i ⟶ A.left} {g : ∀ i, X' i ⟶ V i} (h : ∀ i, IsPullback (φ i) (g i) A.hom (f i)) {P Q : LB A.left}
    (hP : P.IsLB) (hQ : Q.IsLB) (hi : ∀ i, LBIso (P.pull (φ i)) (Q.pull (φ i))) (s : (P.pull (eSec A)).Gen)
    (hs : s.IsGen) (t : (Q.pull (eSec A)).Gen) (ht : t.IsGen) : LBIso P Q := by sorry
