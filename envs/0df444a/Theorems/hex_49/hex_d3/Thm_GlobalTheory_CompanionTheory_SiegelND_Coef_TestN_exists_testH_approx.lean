-- Prove2me | Theorems.hex_49.hex_d3.Thm_GlobalTheory_CompanionTheory_SiegelND_Coef_TestN_exists_testH_approx
-- name    : GlobalTheory.CompanionTheory.SiegelND.Coef.TestN.exists_testH_approx
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-07T18:27:39.353201+00:00
-- url     : https://prove2.me/theorems/49d3d879-ec6c-5751-9b95-28dd7752d755
-- title:
--   Test N: exists test H approx
-- statement:
--   The Test N construction uses the exists test H approx property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HermitianMeasureEulerProduct.lean#L251-L426
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HermitianMeasureEulerProduct.lean#L251-L426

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
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_51.hex_95.Thm_ReciprocityTheory_L2DbarEstimates_Ck_db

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

theorem GlobalTheory.CompanionTheory.SiegelND.Coef.TestN.exists_testH_approx : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (hCM : IsCMExt F E σ) (M : ℕ) (J : Matrix (Fin M) (Fin M) E) (hJ : IsHermND σ J) (n : ℕ), 2 * n < M → ∀ ψ : AddChar (AF F) ℂ, IsCharAF F ψ → ∀ db : Measure (HermR (AF F) σ n), SdHerm F E σ (AF F) ψ n db → ∀ (d : ℕ) (b : Module.Basis (Fin d) F E) (laminf : Measure (Ainf F)) (lam : ∀ v : HeightOneSpectrum (𝓞 F), Measure (Fv F v)), GlobalTheory.CompanionTheory.SW.IsStdInf laminf → (∀ v, GlobalTheory.CompanionTheory.SW.IsStdV v (lam v)) → ∃ S₁ : Finset (HeightOneSpectrum (𝓞 F)), ∀ S, S₁ ⊆ S → ∃ (ρ : ℕ → HermR (Ainf F) σ n → ℝ) (U : ℕ → ∀ v : HeightOneSpectrum (𝓞 F), Set (HermR (Fv F v) σ n)), (∀ k, Continuous (ρ k) ∧ HasCompactSupport (ρ k) ∧ (∀ y, 0 ≤ ρ k y) ∧ 0 < ∫ y, ρ k y ∂(GlobalTheory.CompanionTheory.SW.coordHerm (Ainf F) σ b laminf n)) ∧ Filter.Tendsto (fun k => tsupport (ρ k)) Filter.atTop (nhds (0 : HermR (Ainf F) σ n)).smallSets ∧ (∀ k v, IsCompact (U k v) ∧ IsOpen (U k v) ∧ (0 : HermR (Fv F v) σ n) ∈ U k v ∧ 0 < (GlobalTheory.CompanionTheory.SW.coordHerm (Fv F v) σ b (lam v) n (U k v)).toReal) ∧ (∀ v, Filter.Tendsto (fun k => U k v) Filter.atTop (nhds (0 : HermR (Fv F v) σ n)).smallSets) ∧ (∀ k, Integrable (fouH σ ψ db (testH σ b (ρ k) S (U k))) db ∧ ∀ z, ∫ y, fouH σ ψ db (testH σ b (ρ k) S (U k)) y * ψ (pairHerm (AF F) σ n y z) ∂db = testH σ b (ρ k) S (U k) (-z)) ∧ (∀ k, ∫ y, testH σ b (ρ k) S (U k) y ∂db = ((∫ y, ρ k y ∂(GlobalTheory.CompanionTheory.SW.coordHerm (Ainf F) σ b laminf n) : ℝ) : ℂ) * ∏ v ∈ S, ((GlobalTheory.CompanionTheory.SW.coordHerm (Fv F v) σ b (lam v) n (U k v)).toReal : ℂ)) ∧ (∀ k y, ‖fouH σ ψ db (testH σ b (ρ k) S (U k)) y‖ ≤ ‖∫ w, testH σ b (ρ k) S (U k) w ∂db‖) ∧ ∀ y, Filter.Tendsto (fun k => fouH σ ψ db (testH σ b (ρ k) S (U k)) y / ∫ w, testH σ b (ρ k) S (U k) w ∂db) Filter.atTop (nhds ((intH σ b n S).indicator (fun _ => (1 : ℂ)) (hermFin σ y))) := by sorry
