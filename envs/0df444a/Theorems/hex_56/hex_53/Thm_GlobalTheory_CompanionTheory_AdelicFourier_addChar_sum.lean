-- Prove2me | Theorems.hex_56.hex_53.Thm_GlobalTheory_CompanionTheory_AdelicFourier_addChar_sum
-- name    : GlobalTheory.CompanionTheory.AdelicFourier.addChar_sum
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T14:04:51.318023+00:00
-- url     : https://prove2.me/theorems/5653dcc0-fc4e-5070-bad6-7f0a499ce10b
-- title:
--   Adelic Fourier: add Char sum
-- statement:
--   The Adelic Fourier construction uses the add Char sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ElementarySubgroupInvariance.lean#L66-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ElementarySubgroupInvariance.lean#L66-L72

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

theorem GlobalTheory.CompanionTheory.AdelicFourier.addChar_sum {A σ : Type*} [AddCommMonoid A] (φ : AddChar A Circle) (s : Finset σ)
    (v : σ → A) : φ (∑ i ∈ s, v i) = ∏ i ∈ s, φ (v i) := by sorry
