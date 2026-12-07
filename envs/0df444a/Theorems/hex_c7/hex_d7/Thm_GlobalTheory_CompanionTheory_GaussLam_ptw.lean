-- Prove2me | Theorems.hex_c7.hex_d7.Thm_GlobalTheory_CompanionTheory_GaussLam_ptw
-- name    : GlobalTheory.CompanionTheory.GaussLam.ptw
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T18:02:44.650132+00:00
-- url     : https://prove2.me/theorems/c7d7fca3-8c0b-522a-a904-d12c33faea6e
-- title:
--   Gauss Lam: ptw
-- statement:
--   The Gauss Lam construction uses the ptw property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WeilGaussConstantHypothesis.lean#L23-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WeilGaussConstantHypothesis.lean#L23-L71

import Mathlib
import Definitions.hex_44.hex_6c.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WSteps
import Definitions.hex_66.hex_80.Def_GroundTheory_LocalFields_QuadraticAbelian_WeilRepQuadratic
import Definitions.hex_59.hex_50.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GTil
import Definitions.hex_77.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeilModulusHypothesis
import Definitions.hex_90.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsHaarMeasureComapSubtype
import Definitions.hex_b5.hex_59.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuadraticExtensionTestVectorBound
import Definitions.hex_f5.hex_96.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsSchwartzZetaSeparatingCharacterStatement
import Definitions.hex_eb.hex_3d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuadraticCharacterNormGroupStatement
import Definitions.hex_bb.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeilConstantQuadraticCharacterStatement
import Definitions.hex_a2.hex_86.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormGroupIndexTwoStatement
import Definitions.hex_b6.hex_60.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SchwartzNormFormPullbackStatement
import Definitions.hex_2e.hex_aa.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousAlgebraNormStatement
import Definitions.hex_69.hex_d7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeilGaussConstantSquareStatement
import Definitions.hex_1f.hex_62.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeilGaussConstantNormOneStatement
import Definitions.hex_f0.hex_cf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousEqOfSchwartzPairingStatement
import Definitions.hex_d8.hex_92.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeilGaussConstantHypothesis
import Theorems.hex_51.hex_79.Thm_GlobalTheory_SmGL_IsSubquotient_refl
import Theorems.hex_20.hex_87.Thm_GroundTheory_Automorphic_Spherical_DomLE_refl
import Theorems.hex_3d.hex_41.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_refl

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData
open scoped ValuativeRel NNReal ENNReal
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GaussLam

theorem GlobalTheory.CompanionTheory.GaussLam.ptw : ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [MeasurableSpace F] [BorelSpace F] (E : Type) [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E] [MeasurableSpace E] [BorelSpace E] [Algebra F E] [ValuativeExtension F E] [FiniteDimensional F E] [Algebra.IsSeparable F E] [Fact (Module.finrank F E = 2)] (χ : AddChar F Circle), Continuous χ → χ ≠ 1 → ∀ σ : E ≃ₐ[F] E, σ ≠ AlgEquiv.refl → ∀ η : Fˣ →* ℂˣ, Continuous η → (∀ a : Fˣ, ((η a : ℂˣ) : ℂ) = nsg E (a : F)) → ∀ γ : ℂ, (∀ (a : Fˣ), ∀ Φ ∈ SBE E, ∫ u, (χ ((a : F) * Algebra.norm F u) : ℂ) * FTE E χ σ Φ u ∂muE E χ = γ * nsg E (a : F) * (((modulus (a : F) : ℝ)⁻¹ : ℝ) : ℂ) * ∫ z, (χ (-(Algebra.norm F z) / a) : ℂ) * Φ z ∂muE E χ) → ∀ g : F → ℂ, g ∈ schwartzBruhat F → g 0 = 0 → ∀ w : E, localFourier (muE E χ) (chE E χ) (fun x : E => localFourier (selfDualMeasure χ) χ g (Algebra.norm F x)) w = γ * GlobalTheory.CompanionTheory.GaussLam.hAvg E χ g (Algebra.norm F w) := by sorry
