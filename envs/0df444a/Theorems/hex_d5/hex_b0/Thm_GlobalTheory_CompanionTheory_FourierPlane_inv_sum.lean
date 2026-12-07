-- Prove2me | Theorems.hex_d5.hex_b0.Thm_GlobalTheory_CompanionTheory_FourierPlane_inv_sum
-- name    : GlobalTheory.CompanionTheory.FourierPlane.inv_sum
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T14:54:30.235594+00:00
-- url     : https://prove2.me/theorems/d5b0a30c-28d2-53f8-9745-84472538d8d4
-- title:
--   Fourier Plane: inv sum
-- statement:
--   The Fourier Plane construction uses the inv sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalFunctionalEquationNinthHypothesis.lean#L62-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalFunctionalEquationNinthHypothesis.lean#L62-L81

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

theorem GlobalTheory.CompanionTheory.FourierPlane.inv_sum {ψ : AddChar F Circle} (hψ : Continuous ψ) (hψ1 : ψ ≠ 1) {n : ℕ} {f g : Fin n → F → ℂ}
    (hf : ∀ i, f i ∈ schwartzBruhat F) (hg : ∀ i, g i ∈ schwartzBruhat F) (z : Fin 2 → F) :
    ∫ ξ : Fin 2 → F, (∑ i, localFourier (selfDualMeasure ψ) ψ (f i) (-ξ 0) *
        localFourier (selfDualMeasure ψ) ψ (g i) (-ξ 1)) * (ψ (ξ 0 * z 0 + ξ 1 * z 1) : ℂ) ∂LFS.vol2 ψ =
      ∑ i, f i (z 0) * g i (z 1) := by sorry
