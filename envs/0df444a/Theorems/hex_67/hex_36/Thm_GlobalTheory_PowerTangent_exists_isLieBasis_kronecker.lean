-- Prove2me | Theorems.hex_67.hex_36.Thm_GlobalTheory_PowerTangent_exists_isLieBasis_kronecker
-- name    : GlobalTheory.PowerTangent.exists_isLieBasis_kronecker
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T20:21:43.543507+00:00
-- url     : https://prove2.me/theorems/67361b14-c0d5-50b7-9898-b8a702799498
-- title:
--   Power Tangent: exists is Lie Basis kronecker
-- statement:
--   The Power Tangent construction uses the exists is Lie Basis kronecker property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/SiegelFamilyTangentDimensionBound.lean#L204-L239
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/SiegelFamilyTangentDimensionBound.lean#L204-L239

import Mathlib
import Definitions.hex_bc.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_IsGaloisCover
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_00.hex_70.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_OneArc
import Definitions.hex_af.hex_70.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LineBundleIsoLinCombSymmBiadditiveSubstitution
import Definitions.hex_84.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SharpRelations
import Definitions.hex_bb.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_HomLieEquivScalarTmul
import Definitions.hex_b2.hex_22.Def_Development_AbelianVarietyTheory_Statements_FundamentalDomains_ExistsIsAddFundamentalDomain
import Definitions.hex_28.hex_50.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_BiadditiveOfTrivAxes
import Definitions.hex_9a.hex_56.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsKsMatrixStatement
import Definitions.hex_d9.hex_41.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_FinrankSymmCommutantKroneckerLeStatement
import Definitions.hex_97.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ThetaLevelAbelianSchemeConstOverDualNumbersStatement
import Definitions.hex_c8.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ThetaLevelPullbackIdCompCancelStatement
import Definitions.hex_18.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsThetaLevelAbelianSchemePullback
import Definitions.hex_12.hex_57.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SiegelFamilyTangentDimensionBound
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9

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
open GlobalTheory GlobalTheory.PowerTangent
open GlobalTheory.Serre GlobalTheory.SharpRel

theorem GlobalTheory.PowerTangent.exists_isLieBasis_kronecker {K : Type} [Field K] {S : Scheme.{0}} {A C : Over S} {A₀ : Over (Sp K)} [GrpObj A]
    [GrpObj C] [IsCommMonObj C] [GrpObj A₀] [IsCommMonObj A₀] {x : Sp K ⟶ S} {φ : A₀.left ⟶ A.left}
    (hφ : IsGrpPullback A₀ A x φ) {n h : ℕ} (pr : Fin (n + 1) → (A ⟶ C)) (hpr : ∀ u, IsMonHom (pr u))
    (hinj : ∀ (T : Over S) (y y' : T ⟶ A), (∀ u, y ≫ pr u = y' ≫ pr u) → y = y')
    (f : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ → (A ⟶ A)) (hf : ∀ m u, f m ≫ pr u = ∏ v, pr v ^ m u v)
    (hd : SmoothOfRelativeDimension ((n + 1) * h) A₀.hom) :
    ∃ (v : Fin ((n + 1) * h) → (epsR K ⟶ A₀)) (f₀ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ → (A₀ ⟶ A₀)),
      IsLieBasis v ∧ (∀ m, (f₀ m).left ≫ φ = φ ≫ (f m).left) ∧ ∀ m j,
        IsLieComb (fun i => Matrix.reindex finProdFinEquiv finProdFinEquiv
          (Matrix.kronecker (m.map (Int.cast : ℤ → K)) (1 : Matrix (Fin h) (Fin h) K)) i j) v (v j ≫ f₀ m) := by sorry
