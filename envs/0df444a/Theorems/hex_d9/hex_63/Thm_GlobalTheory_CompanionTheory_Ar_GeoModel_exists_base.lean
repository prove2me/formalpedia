-- Prove2me | Theorems.hex_d9.hex_63.Thm_GlobalTheory_CompanionTheory_Ar_GeoModel_exists_base
-- name    : GlobalTheory.CompanionTheory.Ar.GeoModel.exists_base
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T03:23:36.82976+00:00
-- url     : https://prove2.me/theorems/d963030b-77ad-53ed-aeb8-0eaaa138a0ef
-- title:
--   Geo Model: exists base
-- statement:
--   The Geo Model construction uses the exists base property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/GlobalSncChartSystem.lean#L186-L242
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/GlobalSncChartSystem.lean#L186-L242

import Mathlib
import Definitions.hex_28.hex_ca.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsPeriodAtRestrict
import Definitions.hex_bf.hex_f0.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EmbedsGeneric
import Definitions.hex_b2.hex_f7.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_GoodOrigin
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_eb.hex_ac.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IntegralClosureHeightEqOneOfLiesOver
import Definitions.hex_04.hex_2b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_PotentialsBoundedRegSettingEqReference
import Definitions.hex_97.hex_d7.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_FlatLineGenerator
import Definitions.hex_99.hex_a0.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_CardComapMulFinsumEqFinsumFibres
import Definitions.hex_43.hex_31.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SncPts
import Definitions.hex_9a.hex_72.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenMapStalkMap
import Definitions.hex_5b.hex_07.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_NotInFibreOfIsUnit
import Definitions.hex_cd.hex_8c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieLatticeStableUnderAction
import Definitions.hex_a5.hex_52.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ProjectiveOverCoordsExistStatement
import Definitions.hex_aa.hex_f0.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CoordOverIntOfFiniteOrderStatement
import Definitions.hex_9a.hex_13.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CoordsProductRefinementStatement
import Definitions.hex_cc.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsProperIntegralModelStatement
import Definitions.hex_69.hex_06.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DominatesOfCoordsRegularStatement
import Definitions.hex_a8.hex_af.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenericFibreProjectiveEmbeddingStatement
import Definitions.hex_50.hex_f1.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenericPointGenericFibreStatement
import Definitions.hex_58.hex_3f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenericPointMemDenseOpenStatement
import Definitions.hex_a4.hex_65.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenericPointLiftAlongIsoStatement
import Definitions.hex_e2.hex_85.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SmoothSchemeStalksDomainsStatement
import Definitions.hex_1f.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ClosedInProductProjectiveStatement
import Definitions.hex_49.hex_b2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_EveryComponentInSomeChartStatement
import Definitions.hex_0e.hex_22.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CoordsGenerateFunctionFieldStatement
import Definitions.hex_6f.hex_78.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CoordChartsMatchRegularStatement
import Definitions.hex_17.hex_5e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CharZeroIffNonzeroUnitsStatement
import Definitions.hex_b2.hex_ee.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegularRingDeterminesComponentStatement
import Definitions.hex_8a.hex_3e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegularRingsEqualImagesEqualStatement
import Definitions.hex_56.hex_f1.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CharZeroCentreOfComplexStatement
import Definitions.hex_33.hex_2a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SncPatchAtEachComponentStatement
import Definitions.hex_1f.hex_46.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeCptProjectiveModelStatement
import Definitions.hex_4f.hex_23.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsCoordsOfGenericPointStatement
import Definitions.hex_f6.hex_94.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ComponentGenericIsGenericPointStatement
import Definitions.hex_a1.hex_11.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenericPointFactorsOpenStatement
import Definitions.hex_d8.hex_27.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsFiniteExtensionPrimesStatement
import Definitions.hex_c4.hex_0e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CoordsAfterFiniteExtensionStatement
import Definitions.hex_8d.hex_dc.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeCptInteriorGenericStatement
import Definitions.hex_9c.hex_ab.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeCptAwayFromPrimesStatement
import Definitions.hex_cb.hex_55.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenericTrdegEqDimensionStatement
import Definitions.hex_d7.hex_63.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsBlockRefinementLinesStatement
import Definitions.hex_81.hex_e4.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LatticeGlueOverPrimesStatement
import Definitions.hex_62.hex_41.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LatticeEigenVectorBundleStatement
import Definitions.hex_82.hex_4b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieOmegaLatticeVectorBundleStatement
import Definitions.hex_d0.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LabelEmbeddingInjectiveStatement
import Definitions.hex_89.hex_af.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LatticeTensorPowerLineBundleStatement
import Definitions.hex_9e.hex_ee.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_NormalCptIffNormalSchemeStatement
import Definitions.hex_db.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegAtNoetherianModelNoetherianStatement
import Definitions.hex_90.hex_7b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ProjectiveModelOverBaseStatement
import Definitions.hex_66.hex_f9.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DenseOpenGenericFibreStatement
import Definitions.hex_68.hex_bc.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenericFibreOpenCoordsStatement
import Definitions.hex_f9.hex_45.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SncPointsTransferDominatingStatement
import Definitions.hex_5c.hex_52.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsProjectiveCoordModelStatement
import Definitions.hex_4a.hex_00.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SncModelBoundaryCoordsStatement
import Definitions.hex_35.hex_99.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LatticeFramesAwayPrimeStatement
import Definitions.hex_c4.hex_5e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DetLatticeLineBundleStatement
import Definitions.hex_89.hex_03.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_VerticalDivisorDegreeStatement
import Definitions.hex_61.hex_45.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GlobalSncChartSystem
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_b0.hex_7e.Thm_GlobalTheory_CompanionTheory_Ar_LieVal_exists_base
import Theorems.hex_5d.hex_df.Thm_GlobalTheory_Ex_UnitNorm_exists_base
import Theorems.hex_61.hex_1c.Thm_GlobalTheory_Ex_UnitVal_exists_base
import Theorems.hex_1b.hex_23.Thm_GlobalTheory_ZM_CycBase_exists_base

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.SncBase
open GroundTheory.Heights₂.Heights.LowerBoundFree
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.GeoModel

theorem GlobalTheory.CompanionTheory.Ar.GeoModel.exists_base (hRes : ResK.ResKStatement) (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H)
    (l : Tor.Level H) (Xo : Moduli D l) (c : Coeff l) (Y : Model Xo c (algebraMap (𝓞 c.F) c.F)) (Ω₀ : Type) [Field Ω₀]
    (ξ₀ : Spec (CommRingCat.of Ω₀) ⟶ Y.X) (hg : IsCptGen ξ₀) (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    ∃ (Ω : Type) (_ : Field Ω) (_ : CharZero Ω) (K : Type) (_ : Fintype K) (J : K → Type) (_ : ∀ k, Fintype (J k))
      (y : (Σ k, J k) → Ω) (M₁ : PModel ℤ (fun c' : (k : K) → J k => ∏ k, y ⟨k, c' k⟩)) (f₁ : M₁.X ⟶ Y.X)
      (y₀ : Sp Ω ⟶ Xo.XF c) (i : Ω₀ →+* Ω), Nonempty K ∧ (letI := i.toAlgebra; FiniteDimensional Ω₀ Ω) ∧
      Flat.NormalCpt M₁.ξ ∧ M₁.ξ ≫ f₁ = y₀ ≫ Y.j ∧ M₁.ξ ≫ f₁ = spMap i ≫ ξ₀ ∧
      (∀ p ∈ S, FullTorsion Y.t.G (M₁.ξ ≫ f₁) (p ^ 4)) ∧ (∀ p ∈ S, ∃ ζ : Ω, IsPrimitiveRoot ζ (p ^ 4)) ∧
      SncPts M₁.ξ D.dim {p | Char0 M₁.ξ p ∧ p.1 ∉ f₁ ⁻¹' abLocus Y.t.G} ∧
      Algebra.trdeg ℤ Ω = ((D.dim : ℕ) : Cardinal) := by sorry
