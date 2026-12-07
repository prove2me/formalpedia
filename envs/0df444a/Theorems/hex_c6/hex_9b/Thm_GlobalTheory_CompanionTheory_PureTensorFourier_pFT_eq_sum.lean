-- Prove2me | Theorems.hex_c6.hex_9b.Thm_GlobalTheory_CompanionTheory_PureTensorFourier_pFT_eq_sum
-- name    : GlobalTheory.CompanionTheory.PureTensorFourier.pFT_eq_sum
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T16:16:59.593762+00:00
-- url     : https://prove2.me/theorems/c69badaa-3443-5f6d-92ad-55258976cc0f
-- title:
--   Pure Tensor Fourier: p FT eq sum
-- statement:
--   The Pure Tensor Fourier construction uses the p FT eq sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalFunctionalEquationThirdHypothesis.lean#L24-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalFunctionalEquationThirdHypothesis.lean#L24-L43

import Mathlib
import Definitions.hex_8f.hex_d6.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WhittakerFunctionalEquationAdditive
import Definitions.hex_94.hex_f8.Def_GroundTheory_HeightsAndTheta_Theta_WeilBox
import Definitions.hex_5d.hex_6d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BigCellKernelBoundedSupport
import Definitions.hex_1f.hex_98.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PureTensorDecompositionLocal
import Definitions.hex_19.hex_c8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalFunctionalEquationThirdHypothesis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData GroundTheory.Heights₂.Theta
open scoped ValuativeRel
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PureTensorFourier
open GlobalTheory.CompanionTheory.BigCell.PhdSupp
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]

theorem GlobalTheory.CompanionTheory.PureTensorFourier.pFT_eq_sum (ψ : AddChar F Circle) (hψ : Continuous ψ)
    (Φ : Matrix (Fin 2) (Fin 3) F → ℂ) {n : ℕ} (Φ₁ : Fin n → Matrix (Fin 2) (Fin 2) F → ℂ)
    (Φ₂ : Fin n → (Fin 2 → F) → ℂ) (h₂ : ∀ i, Φ₂ i ∈ GodementSectionLocal.schwartzBruhat2 F)
    (hΦ : ∀ A y, Φ (cat3 A y) = ∑ i, Φ₁ i A * Φ₂ i y)
    (A : Matrix (Fin 2) (Fin 2) F) (ξ : Fin 2 → F) :
    pFT ψ Φ A ξ = ∑ i, Φ₁ i A * fourierPi ψ (Φ₂ i) (-ξ) := by sorry
