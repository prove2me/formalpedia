-- Prove2me | Theorems.hex_c6.hex_a0.Thm_GlobalTheory_CompanionTheory_Ar_Conj_ModelNefness_flag_at
-- name    : GlobalTheory.CompanionTheory.Ar.Conj.ModelNefness.flag_at
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T06:33:57.723629+00:00
-- url     : https://prove2.me/theorems/c6a092c5-db3b-5de1-8364-386ad4a76c4f
-- title:
--   Model Nefness: flag at
-- statement:
--   The Model Nefness construction uses the flag at property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/M2ModelOfCurveBound.lean#L116-L158
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/M2ModelOfCurveBound.lean#L116-L158

import Mathlib
import Definitions.hex_ed.hex_d5.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_CurveSemiAbelianConjecture
import Definitions.hex_81.hex_15.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_SeparableFormGroupElementFixesUniquePositiveLine
import Definitions.hex_d7.hex_62.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_Proportional
import Definitions.hex_5a.hex_4f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FunctionFieldModelExistsStatement
import Definitions.hex_57.hex_95.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CurveThroughCoordinatesStatement
import Definitions.hex_d0.hex_d4.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CurveLieEigenDecompositionStatement
import Definitions.hex_00.hex_0b.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_NefThresholdGapConditionStatement
import Definitions.hex_99.hex_3e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FunctionFieldDegreeEqStatement
import Definitions.hex_0e.hex_4e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CurveLieLatticeDegreeStatement
import Definitions.hex_48.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FunctionFieldCurveExistsStatement
import Definitions.hex_7a.hex_51.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CurveLatticeDegreeFormulaStatement
import Definitions.hex_59.hex_99.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CurveDegreeUniqueStatement
import Definitions.hex_65.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_SplitCharactersUnramifiedStatement
import Definitions.hex_cf.hex_33.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LatticeEigenVectorBundle
import Definitions.hex_03.hex_00.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_EigenspaceDecompositionInternalStatement
import Definitions.hex_82.hex_4b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieOmegaLatticeVectorBundleStatement
import Definitions.hex_fa.hex_23.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelFiniteProjectiveStatement
import Definitions.hex_cd.hex_8c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieLatticeStableUnderAction
import Definitions.hex_f5.hex_57.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsUnitIffUnitAt
import Definitions.hex_2b.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsLieModel
import Definitions.hex_f8.hex_18.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelExistsUniqueAct
import Definitions.hex_ce.hex_83.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_M2ModelOfCurveBound
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_39.hex_0d.Thm_GlobalTheory_CompanionTheory_Ar_IsCtrOf_comp
import Theorems.hex_c1.hex_59.Thm_P2M_GroundTheory_Global_firstInequality__66e81aacc9f0
import Theorems.hex_13.hex_02.Thm_P2M_UpperTheory_Reformulated_B_AdicCompleteRootExistence_exists_root_of_dvd__8130b8fccf10
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca
import Theorems.hex_c8.hex_a1.Thm_P2M_UpperTheory_Reformulated_B_CyclicSubtraction_apply_eq_of_cycSub_eq_zero__fe379387d69c
import Theorems.hex_88.hex_6d.Thm_P2M_UpperTheory_Reformulated_B_DYla1_main__4c524b73bdcb
import Theorems.hex_e2.hex_e7.Thm_P2M_UpperTheory_Reformulated_B_ExistsValuationSubLeOne_exists_valuation_sub_le_one__2c694883c8a0
import Theorems.hex_80.hex_4f.Thm_P2M_UpperTheory_Reformulated_B_FrechetDerivEvaluation_hasFDerivAt_eval__c9547fbfe4f6
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_05.hex_d2.Thm_P2M_UpperTheory_Reformulated_B_Qi28_exists_extend__36ded2848554
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Conj GlobalTheory.CompanionTheory.Ar.Conj.ModelNefness
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X}
open Module

theorem GlobalTheory.CompanionTheory.Ar.Conj.ModelNefness.flag_at (E : Type) [Field E] [NumberField E] [CharZero Ω] (hg : IsCptGen ξ)
    {K k : Type} [Field K] [Field k] [Algebra k K] (C : ACurve K) (z : Spec (CommRingCat.of K) ⟶ X) (Y : CurveIn C z)
    (G : Over X) [GrpObj G] [IsCommMonObj G] (hsm : Smooth G.hom) (act : OAct (𝓞 E) G)
    (V : Type) [AddCommGroup V] [Module Ω V] (M : LieModel G ξ V)
    (Vz : Type) [AddCommGroup Vz] [Module K Vz] [FiniteDimensional K Vz] (Mz : LieModel G z Vz)
    (r : 𝓞 E →+* Module.End Ω V) (rz : 𝓞 E →+* Module.End K Vz) (hr : M.IsActOf act.act r)
    (hrz : Mz.IsActOf act.act rz) (I : Type) [Fintype I] (σ : I → (𝓞 E →+* Ω)) (χ : I → (𝓞 E →+* k))
    (hσ : Function.Injective σ) (hcard : Fintype.card I = finrank ℚ E) (hχ : IsSplit χ)
    (h₀ : genPt ξ ⤳ centre z) (h : ∀ i, genPt ξ ⤳ centre (Y.x i)) (S : Set (Cpt ξ))
    (hz : (⟨centre z, h₀⟩ : Cpt ξ) ∈ S) (hS : ∀ i, (⟨centre (Y.x i), h i⟩ : Cpt ξ) ∈ S)
    (hreg : ∀ q ∈ S, ∀ s a, σ s a ∈ regAt ξ q) (hdisc : ∀ q ∈ S, unitAt ξ q ((discr E : ℤ) : Ω))
    (hval : ∀ s a, ValAt ξ z (σ s a) (algebraMap k K (χ s a)))
    (s₀ : I) {n : ℕ} (b : Fin n → V) (hb : LinearIndependent Ω b)
    (hspan : Submodule.span Ω (Set.range b) = eigSp r (σ s₀)) (hfl : (M.eigLat r (σ s₀)).IsFlagVBOn S b) :
    ∃ W : ℕ → Submodule K Vz, W 0 = ⊥ ∧ W n = eigSp rz ((algebraMap k K).comp (χ s₀)) ∧
      ∀ s : Fin n, Y.IsDeg ((M.eigLat r (σ s₀)).gr b s)
        (subDeg C (Y.lieLat Mz) (W (s + 1)) - subDeg C (Y.lieLat Mz) (W s)) := by sorry
