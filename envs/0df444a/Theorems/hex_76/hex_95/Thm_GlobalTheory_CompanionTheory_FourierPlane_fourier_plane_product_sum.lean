-- Prove2me | Theorems.hex_76.hex_95.Thm_GlobalTheory_CompanionTheory_FourierPlane_fourier_plane_product_sum
-- name    : GlobalTheory.CompanionTheory.FourierPlane.fourier_plane_product_sum
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T14:55:40.852942+00:00
-- url     : https://prove2.me/theorems/769517e7-07ce-571d-8ee9-b5beaf3b82af
-- title:
--   Fourier Plane: fourier plane product sum
-- statement:
--   The Fourier Plane construction uses the fourier plane product sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalFunctionalEquationNinthHypothesis.lean#L39-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalFunctionalEquationNinthHypothesis.lean#L39-L60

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

theorem GlobalTheory.CompanionTheory.FourierPlane.fourier_plane_product_sum {ψ : AddChar F Circle} (hψ : Continuous ψ) {n : ℕ} {f g : Fin n → F → ℂ}
    (hf : ∀ i, f i ∈ schwartzBruhat F) (hg : ∀ i, g i ∈ schwartzBruhat F) (ξ : Fin 2 → F) :
    ft2 ψ (fun y => ∑ i, f i (y 0) * g i (y 1)) ξ =
      ∑ i, localFourier (selfDualMeasure ψ) ψ (f i) (-ξ 0) *
        localFourier (selfDualMeasure ψ) ψ (g i) (-ξ 1) := by sorry
