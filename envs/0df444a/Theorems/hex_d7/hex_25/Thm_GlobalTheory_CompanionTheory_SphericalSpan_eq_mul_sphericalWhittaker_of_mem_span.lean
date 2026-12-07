-- Prove2me | Theorems.hex_d7.hex_25.Thm_GlobalTheory_CompanionTheory_SphericalSpan_eq_mul_sphericalWhittaker_of_mem_span
-- name    : GlobalTheory.CompanionTheory.SphericalSpan.eq_mul_sphericalWhittaker_of_mem_span
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T14:50:02.406268+00:00
-- url     : https://prove2.me/theorems/d7253a91-d057-5efb-8450-c4aa04a2d07b
-- title:
--   Spherical Span: eq mul spherical Whittaker of mem span
-- statement:
--   The Spherical Span construction uses the eq mul spherical Whittaker of mem span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnramifiedWhittakerSphericalSpan.lean#L40-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnramifiedWhittakerSphericalSpan.lean#L40-L100

import Mathlib
import Definitions.hex_cb.hex_cd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_RationalPrimesBelowPlaces
import Definitions.hex_09.hex_30.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnramifiedWhittakerSphericalSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Global.AdicLiesOver
open Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3
open scoped NumberField.AdeleRing ValuativeRel
set_option maxSynthPendingDepth 1
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SphericalSpan
open GroundTheory.Automorphic.HeckeAlgebra GroundTheory.Automorphic.Spherical
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
variable [MeasurableSpace (GL (Fin n) F)] [BorelSpace (GL (Fin n) F)]
  (μ : Measure (GL (Fin n) F)) [μ.IsHaarMeasure]
include μ

theorem GlobalTheory.CompanionTheory.SphericalSpan.eq_mul_sphericalWhittaker_of_mem_span {ψ₀ : AddChar F ℂ} (hψ₀ : ∀ x ∈ 𝒪[F], ψ₀ x = 1)
    (hψ₁ : ∃ x : F, (GLnLocal.uniformizer F : F) * x ∈ 𝒪[F] ∧ ψ₀ x ≠ 1) (z : Fin n → ℂˣ)
    {W : GL (Fin n) F → ℂ}
    (hW : W ∈ Submodule.span ℂ {f : GL (Fin n) F → ℂ | ∃ h : GL (Fin n) F,
      f = fun g => Spherical.sphericalWhittaker ψ₀ z (g * h)})
    (hWK : ∀ g, ∀ k ∈ GLnLocal.integralGL F n, W (g * k) = W g) (g : GL (Fin n) F) :
    W g = W 1 * Spherical.sphericalWhittaker ψ₀ z g := by sorry
