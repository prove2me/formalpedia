-- Prove2me | Theorems.hex_bd.hex_22.Thm_GlobalTheory_CompanionTheory_FourierPlane_fourier_inversion_plane_explicit
-- name    : GlobalTheory.CompanionTheory.FourierPlane.fourier_inversion_plane_explicit
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T14:55:44.361179+00:00
-- url     : https://prove2.me/theorems/bd226c67-06cf-5116-98f2-d419c24c17ea
-- title:
--   Fourier Plane: fourier inversion plane explicit
-- statement:
--   The Fourier Plane construction uses the fourier inversion plane explicit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalFunctionalEquationNinthHypothesis.lean#L120-L149
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalFunctionalEquationNinthHypothesis.lean#L120-L149

import Mathlib
import Definitions.hex_8f.hex_d6.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WhittakerFunctionalEquationAdditive
import Definitions.hex_1f.hex_98.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PureTensorDecompositionLocal
import Definitions.hex_ea.hex_85.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalFunctionalEquationNinthHypothesis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData
open scoped ValuativeRel
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FourierPlane
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]

theorem GlobalTheory.CompanionTheory.FourierPlane.fourier_inversion_plane_explicit : ForS fun F _ _ _ _ _ _ ψ => ∀ φ : (Fin 2 → F) → ℂ,
    φ ∈ GodementSectionLocal.schwartzBruhat2 F →
    (fun ξ : Fin 2 → F => ∫ y, φ y * (ψ (-(ξ 0 * y 0 + ξ 1 * y 1)) : ℂ) ∂LFS.vol2 ψ) ∈
        GodementSectionLocal.schwartzBruhat2 F ∧
      ∀ z : Fin 2 → F, ∫ ξ : Fin 2 → F, (∫ y, φ y * (ψ (-(ξ 0 * y 0 + ξ 1 * y 1)) : ℂ) ∂LFS.vol2 ψ) *
        (ψ (ξ 0 * z 0 + ξ 1 * z 1) : ℂ) ∂LFS.vol2 ψ = φ z := by sorry
