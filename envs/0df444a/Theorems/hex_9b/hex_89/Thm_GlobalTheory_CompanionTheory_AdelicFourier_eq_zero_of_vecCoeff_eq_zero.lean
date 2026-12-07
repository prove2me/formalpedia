-- Prove2me | Theorems.hex_9b.hex_89.Thm_GlobalTheory_CompanionTheory_AdelicFourier_eq_zero_of_vecCoeff_eq_zero
-- name    : GlobalTheory.CompanionTheory.AdelicFourier.eq_zero_of_vecCoeff_eq_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T14:04:41.422882+00:00
-- url     : https://prove2.me/theorems/9b8965cd-b273-54b2-becd-4da8f1518842
-- title:
--   Adelic Fourier: eq zero of vec Coeff eq zero
-- statement:
--   The Adelic Fourier construction uses the eq zero of vec Coeff eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ElementarySubgroupInvariance.lean#L124-L247
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ElementarySubgroupInvariance.lean#L124-L247

import Mathlib
import Definitions.hex_29.hex_53.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_AdelicGaussians_UpperRightUnipotentInvariance
import Definitions.hex_73.hex_5e.Def_GroundTheory_AutomorphicForms_CompactAbelianCharacters
import Definitions.hex_cd.hex_36.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ElementarySubgroupInvariance
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology GroundTheory.Global GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm Ad3 Ad3.GA
open GroundTheory.Automorphic.FourierWhittaker GroundTheory.Automorphic.CompactAbelianFourier
open scoped NumberField.AdeleRing ComplexConjugate Pointwise
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.AdelicFourier
variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι]

theorem GlobalTheory.CompanionTheory.AdelicFourier.eq_zero_of_vecCoeff_eq_zero {f : (ι → 𝔸[K]) → ℂ} (hc : Continuous f)
    (hper : ∀ ξ ∈ vecLattice K ι, ∀ x, f (ξ + x) = f x) (h0 : ∀ ξ, vecCoeff f ξ = 0) : f = 0 := by sorry
