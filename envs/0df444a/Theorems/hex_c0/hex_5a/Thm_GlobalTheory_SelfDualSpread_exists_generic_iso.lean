-- Prove2me | Theorems.hex_c0.hex_5a.Thm_GlobalTheory_SelfDualSpread_exists_generic_iso
-- name    : GlobalTheory.SelfDualSpread.exists_generic_iso
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T13:19:25.046487+00:00
-- url     : https://prove2.me/theorems/c05afa6d-de3a-5db8-a5c9-27a8bd8a2e66
-- title:
--   Self Dual Spread: exists generic iso
-- statement:
--   The Self Dual Spread construction uses the exists generic iso property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbelianExtensionOverNormalBase.lean#L43-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbelianExtensionOverNormalBase.lean#L43-L57

import Mathlib
import Definitions.hex_69.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobPullHomExtAffine
import Definitions.hex_81.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NearIsIsoOfIsProperOfFinitePresentation
import Definitions.hex_6e.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdditiveLiftIff
import Definitions.hex_a8.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsDualOfIsPerfectOfAdditive
import Definitions.hex_2e.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsDualOfIso
import Definitions.hex_b1.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftLeftFst
import Definitions.hex_da.hex_78.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_GenericExistsUniqueOActOfIsGrpPullback
import Definitions.hex_8e.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_EqOfAgreeOnTorsion
import Definitions.hex_c6.hex_16.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsHeckeQuotientTriple
import Definitions.hex_fd.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianExtensionOverNormalBase
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd
import Theorems.hex_35.hex_93.Thm_GlobalTheory_AbDual_IsPerfect_swap
import Theorems.hex_89.hex_1a.Thm_GlobalTheory_AbLaw_CechOne_IsCocycle_swap
import Theorems.hex_eb.hex_6f.Thm_GlobalTheory_IsSymplecticBasisOfType_swap
import Theorems.hex_9f.hex_b1.Thm_GlobalTheory_IsSymplecticBasis_swap
import Theorems.hex_90.hex_96.Thm_GlobalTheory_IsSymplecticFamily_swap
import Theorems.hex_b3.hex_85.Thm_GlobalTheory_SqZero_IsAway_swap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.VB GlobalTheory.LieVB GlobalTheory.DeRham GlobalTheory.DeRhamSheaf GlobalTheory.AbDual GlobalTheory.Cris GlobalTheory.AbDatum
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SelfDualSpread

theorem GlobalTheory.SelfDualSpread.exists_generic_iso (hD : GlobalTheory.Published.DualAbelianScheme) {K : Type} [Field K] (Q : Out.PolAV (Sp K))
    (hΛ : (abelian₂ Q.A Q.L).IsLB) {D : Over (Sp K)} [GrpObj D] {R : LB (Q.A ⊗ D).left} (hR : IsDual Q.A D R)
    (hR' : IsAdditive (swap R)) :
    ∃ x : Q.A ⟶ D, IsMonHom x ∧ IsIso x ∧ CechPic.cls (abelian₂ Q.A Q.L) hΛ = evc hR.isLB (fst Q.A Q.A) (snd Q.A Q.A ≫ x) := by sorry
