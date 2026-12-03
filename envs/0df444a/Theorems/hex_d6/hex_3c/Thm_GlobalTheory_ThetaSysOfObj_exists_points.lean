-- Prove2me | Theorems.hex_d6.hex_3c.Thm_GlobalTheory_ThetaSysOfObj_exists_points
-- name    : GlobalTheory.ThetaSysOfObj.exists_points
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T08:03:12.570045+00:00
-- url     : https://prove2.me/theorems/d63c19cd-ece5-5e03-a51a-539d6b082fe8
-- title:
--   Theta Sys Of Obj: exists points
-- statement:
--   The Theta Sys Of Obj construction uses the exists points property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/ExistsBigThetaSysWithAction.lean#L194-L233
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/ExistsBigThetaSysWithAction.lean#L194-L233

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_66.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidSys
import Definitions.hex_6a.hex_f4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_Splits
import Definitions.hex_42.hex_3e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GtBaseChangeSt
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_27.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_TopAmpExists
import Definitions.hex_5e.hex_b6.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_ArcFamSt
import Definitions.hex_f7.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_HomExtSt
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_FiniteHomogeneousInf
import Definitions.hex_9c.hex_d5.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_ImmersedBy
import Definitions.hex_1a.hex_96.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_UTorsSt
import Definitions.hex_fa.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SemistableReduction__SemistableReductionSt_184d2c70c106979e
import Definitions.hex_9f.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsCoprimeTwoSubRtTwoAddRt
import Definitions.hex_1e.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsThetaSystemOfPolarisedLevelStatement
import Definitions.hex_1d.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ThetaPtEqUnitMulTh
import Definitions.hex_36.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_LineBundleSymmetryHypothesisBaseChange
import Definitions.hex_58.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsSymLiftGlobal
import Definitions.hex_01.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_HasThetaConstantsIffOfThetaLevelPullback
import Definitions.hex_94.hex_73.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_HasThetaConstantsRingBaseChange
import Definitions.hex_ee.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsThetaConstantsLocallyOnBase
import Definitions.hex_a7.hex_27.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ThetaConstantsUniqueUpToUnit
import Definitions.hex_a9.hex_06.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsBigThetaSysWithAction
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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct Pointwise
open GlobalTheory.Models GlobalTheory.ZM
open Classical
open GlobalTheory GlobalTheory.ThetaSysOfObj
open ReciprocityTheory.ChartRestriction.G.Out GlobalTheory.ZH GlobalTheory.SymBaseChange

theorem GlobalTheory.ThetaSysOfObj.exists_points {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] {R : Type} [CommRing R] {g k : ℕ}
    {J : Type} {b : TBase o k} {s : Sp R ⟶ Sp o} (u : TObj g k J b s) (S : ThetaSys o Ω) (ρ : S.Real) (hg : S.g = g)
    {f : Sp S.R ⟶ Sp R} {φ : ρ.P.A.left ⟶ u.A.left} (hp : IsGrpPullback ρ.P.A u.A f φ)
    (h : ∀ (i : Fin S.g) (i₁ i₂ : Fin (2 * g)), (i₁ : ℕ) = i → (i₂ : ℕ) = i + g →
      (ρ.pt (Pi.single (.inl i) 1)).left ≫ φ = f ≫ (u.pt i₁ ^ (S.r * S.N)).left ∧
      (ρ.pt (Pi.single (.inr i) 1)).left ≫ φ = f ≫ (u.pt i₂ ^ (S.r * S.N)).left) :
    ∃ (x : Ix g k → (baseOver (Sp S.R) ⟶ ρ.P.A)) (a : Ix g k → S.Gam),
      (∀ i, x i ^ (S.r * S.N) = ρ.pt (a i)) ∧ (∀ i, (x i).left ≫ φ = f ≫ (u.lab i).left) ∧ ∀ i, x i ^ k = 1 := by sorry
