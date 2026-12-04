-- Prove2me | Theorems.hex_bc.hex_3b.Thm_GlobalTheory_CompanionTheory_Ar_TorusUnif_gram_bound
-- name    : GlobalTheory.CompanionTheory.Ar.TorusUnif.gram_bound
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T04:07:59.119482+00:00
-- url     : https://prove2.me/theorems/bc3b2ba0-d687-550e-bdc6-bba6cbf4d9ad
-- title:
--   Torus Unif: gram bound
-- statement:
--   The Torus Unif construction uses the gram bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/SemiabelianLieMetricHeight.lean#L126-L174
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/SemiabelianLieMetricHeight.lean#L126-L174

import Mathlib
import Definitions.hex_1b.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ToXQFst
import Definitions.hex_f4.hex_39.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocRatio
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_b5.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SABBaseChangeSt
import Definitions.hex_f2.hex_e2.Def_Development_AbelianVarietyTheory_PublishedTheorems_SemiabelianTori_GeometricallyConnectedSplitTorusAff
import Definitions.hex_60.hex_29.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsExcisionNbhdAway
import Definitions.hex_00.hex_8f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelValueLift
import Definitions.hex_09.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsCompactSphere
import Definitions.hex_38.hex_b6.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SemiabelianFiniteCoverTorusStatement
import Definitions.hex_18.hex_71.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TorusInjectiveOnOpenStatement
import Definitions.hex_91.hex_3e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsCocharacterLieModelStatement
import Definitions.hex_b5.hex_c7.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CharValMultiplicativeStatement
import Definitions.hex_7f.hex_d5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CoordsFiniteTypeOverIntegersStatement
import Definitions.hex_d2.hex_78.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AnalyticPointsFiniteCompactStatement
import Definitions.hex_18.hex_d9.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieMetricFinitePullbackStatement
import Definitions.hex_24.hex_00.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieMetricTorusPullbackStatement
import Definitions.hex_f8.hex_b9.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FiniteSurjectiveLiftsPointsStatement
import Definitions.hex_94.hex_df.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IrreducibleClosedIntegralSubschemeStatement
import Definitions.hex_84.hex_f9.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TorusSplitPullbackGenericStatement
import Definitions.hex_1e.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HermitianSquareNormGramStatement
import Definitions.hex_e3.hex_e4.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SemiabelianLieMetricHeight
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_39.hex_0d.Thm_GlobalTheory_CompanionTheory_Ar_IsCtrOf_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca
import Theorems.hex_33.hex_45.Thm_P2M_UpperTheory_Reformulated_B_CommonMajorizingLattice_majLattice_common__06b6d465f20d
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField TensorProduct Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.TorusUnif
open scoped ComplexOrder

theorem GlobalTheory.CompanionTheory.Ar.TorusUnif.gram_bound (X : Scheme.{0}) (Ω : Type) [Field Ω] (K : Type) [Fintype K] (J : K → Type) [∀ k, Fintype (J k)]
    (y : (Σ k, J k) → Ω) (ξ : Sp Ω ⟶ X) (hall : ∀ q : X, genPt ξ ⤳ q)
    (hT : CoordTie ℤ ξ (fun c' : (k : K) → J k => ∏ k, y ⟨k, c' k⟩)) (G : Over X) [GrpObj G] [IsCommMonObj G] [Smooth G.hom]
    (Li : Type) [AddCommGroup Li] [Module Ω Li] (M : LieModel G ξ Li) (h : LieMetric M y)
    (Z' : Scheme.{0}) (f : Z' ⟶ XQ X) (hf : IsFinite f) (G' : Over Z') [GrpObj G'] (Φ : G'.left ⟶ G.left)
    (hP : IsGrpPullback G' G (f ≫ XQ.fst X) Φ)
    (Xc : Type) [AddCommGroup Xc] [Module.Free ℤ Xc] [Module.Finite ℤ Xc] (u : splitTorus Z' Xc ⟶ G') [IsMonHom u]
    (hinj : ∀ (zc : Sp ℂ ⟶ Z') (Mz : LieModel (splitTorus Z' Xc) zc (Xc →+ ℂ)), IsCocharLie Mz →
      ∀ δ, Mz.pt δ ≫ u = 1 → δ = 0) (r : ℕ) (β : Module.Basis (Fin r) ℤ (Xc →+ ℤ)) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (zc : Sp ℂ ⟶ Z') (zX : Sp ℂ ⟶ X) (_ : zc ≫ f ≫ XQ.fst X = zX)
      (Mz : LieModel (splitTorus Z' Xc) zc (Xc →+ ℂ)), IsCocharLie Mz → ∀ v : Fin r → (epsAt zX ⟶ G),
      (∀ a, (v a).left = (Mz.pt ((Int.castAddHom ℂ).comp (β a)) ≫ u).left ≫ Φ) → ∀ w : Fin r → ℂ,
        C⁻¹ * ∑ a, ‖w a‖ ^ 2 ≤ (star w ⬝ᵥ (RootHt.gramAt h zX v *ᵥ w)).re ∧
        (star w ⬝ᵥ (RootHt.gramAt h zX v *ᵥ w)).re ≤ C * ∑ a, ‖w a‖ ^ 2 := by sorry
