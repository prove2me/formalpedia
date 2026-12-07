-- Prove2me | Theorems.hex_7a.hex_b5.Thm_GlobalTheory_CompanionTheory_SiegelND_Coef_TestN_core
-- name    : GlobalTheory.CompanionTheory.SiegelND.Coef.TestN.core
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-07T18:26:43.776847+00:00
-- url     : https://prove2.me/theorems/7ab56e6d-f3ff-5fbf-b429-428c1cf162de
-- title:
--   Test N: core
-- statement:
--   The Test N construction uses the core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HermitianMeasureEulerProduct.lean#L62-L171
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HermitianMeasureEulerProduct.lean#L62-L171

import Mathlib
import Definitions.hex_52.hex_50.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsUnitHermOfDet
import Definitions.hex_35.hex_96.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_IsEulerProd
import Definitions.hex_b1.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CoordForm
import Definitions.hex_df.hex_17.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ArchimedeanHaarScalingNorm
import Definitions.hex_7b.hex_34.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ExistsAdelicHaarCovolumeOne
import Definitions.hex_5e.hex_af.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_SelfDualMap
import Definitions.hex_e2.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SelfDualProdIff
import Definitions.hex_f5.hex_eb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HCoContinuousAddEquivStatement
import Definitions.hex_ff.hex_c4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianCoordinatesNaturalInRingStatement
import Definitions.hex_0f.hex_96.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianPairingInCoordinatesStatement
import Definitions.hex_49.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CoordinateFormSymmetricNondegenerateStatement
import Definitions.hex_7c.hex_b5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianCoordinatesMeasurePreservingStatement
import Definitions.hex_ae.hex_22.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CovolumeOneInvariantUnderMatrixStatement
import Definitions.hex_1a.hex_c7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TestFunctionContinuousCompactSupportAltBis
import Definitions.hex_59.hex_75.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MatrixPreservesIntegersAlmostAllStatement
import Definitions.hex_01.hex_88.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FourierInversionInvariantMatrixStatement
import Definitions.hex_0d.hex_39.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ApproximateIdentityProductBumpsStatement
import Definitions.hex_1b.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProductNeighbourhoodsShrinkCompactOpenStatement
import Definitions.hex_a4.hex_9d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianMeasureEulerProduct
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_d7.hex_18.Thm_Formalism_L2_Col_Fields_Ok_core
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_86.hex_00.Thm_Formalism_ThetaLiftIndependence_GaussOperatorLemmas_core
import Theorems.hex_3d.hex_dc.Thm_GlobalTheory_CuspRep_CG_HasSat_card
import Theorems.hex_4e.hex_f1.Thm_GlobalTheory_InertSign_core
import Theorems.hex_d0.hex_89.Thm_GlobalTheory_LFun_HasParamOff_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_75.hex_84.Thm_GlobalTheory_QuadSymbol_NormIndex_core
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.Published.SiegelOneVector GlobalTheory.CompanionTheory.SiegelND GlobalTheory.CompanionTheory.SiegelND.Coef GlobalTheory.CompanionTheory.SiegelND.Coef.TestN
open scoped TensorProduct ENNReal
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SiegelND GlobalTheory.CompanionTheory.SiegelND.Coef GlobalTheory.CompanionTheory.SiegelND.Coef.TestN
open GlobalTheory.CompanionTheory.Hypotheses₂.OneV.Coef (testT fouA intF boxA)

theorem GlobalTheory.CompanionTheory.SiegelND.Coef.TestN.core (F : Type) [Field F] [NumberField F] (hF : IsTotallyReal F) (ψ : AddChar (AF F) ℂ) (hψ : IsCharAF F ψ)
    (laminf : Measure (Ainf F)) (lam : ∀ v : HeightOneSpectrum (𝓞 F), Measure (Fv F v))
    (hinf : GlobalTheory.CompanionTheory.SW.IsStdInf laminf) (hlam : ∀ v, GlobalTheory.CompanionTheory.SW.IsStdV v (lam v))
    (ι : Type) [Fintype ι] [DecidableEq ι] (B : Matrix ι ι F) (hBs : B.IsSymm) (hBd : B.det ≠ 0)
    (μ : Measure (ι → AF F))
    (hμ : SelfDual μ (fun x y => ψ (dotProduct x ((B.map (algebraMap F (AF F))).mulVec y)))) :
    ∃ S₁ : Finset (HeightOneSpectrum (𝓞 F)), ∀ S, S₁ ⊆ S →
      ∃ (ρ : ℕ → Ainf F → ℝ) (U : ℕ → ∀ v : HeightOneSpectrum (𝓞 F), Set (Fv F v)),
        (∀ k, Continuous (ρ k) ∧ HasCompactSupport (ρ k) ∧ (∀ y, 0 ≤ ρ k y) ∧ 0 < ∫ y, ρ k y ∂laminf) ∧
        Filter.Tendsto (fun k => tsupport (ρ k)) Filter.atTop (nhds (0 : Ainf F)).smallSets ∧
        (∀ k v, IsCompact (U k v) ∧ IsOpen (U k v) ∧ (0 : Fv F v) ∈ U k v) ∧
        (∀ v, Filter.Tendsto (fun k => U k v) Filter.atTop (nhds (0 : Fv F v)).smallSets) ∧
        (∀ k, Continuous (powT (testT (ρ k) S (U k)) : (ι → AF F) → ℂ) ∧
          HasCompactSupport (powT (testT (ρ k) S (U k)) : (ι → AF F) → ℂ)) ∧
        (∀ k, Integrable (fouP ψ (B.map (algebraMap F (AF F))) μ (powT (testT (ρ k) S (U k)))) μ) ∧
        (∀ k, ∫ x, powT (testT (ρ k) S (U k)) x ∂μ =
          (((∫ y, ρ k y ∂laminf : ℝ) : ℂ) * ∏ v ∈ S, (((lam v) (U k v)).toReal : ℂ)) ^ Fintype.card ι) ∧
        (∀ k y, ‖fouP ψ (B.map (algebraMap F (AF F))) μ (powT (testT (ρ k) S (U k))) y‖ ≤
          ‖∫ x, powT (testT (ρ k) S (U k)) x ∂μ‖) ∧
        ∀ y, Filter.Tendsto (fun k => fouP ψ (B.map (algebraMap F (AF F))) μ (powT (testT (ρ k) S (U k))) y /
            ∫ x, powT (testT (ρ k) S (U k)) x ∂μ) Filter.atTop
          (nhds ({x : ι → AF F | ∀ i, sndA F (x i) ∈ intF S}.indicator (fun _ => (1 : ℂ)) y)) := by sorry
