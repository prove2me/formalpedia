-- Prove2me | Theorems.hex_71.hex_ba.Thm_GlobalTheory_CompanionTheory_GJTwo_phk_bound_support
-- name    : GlobalTheory.CompanionTheory.GJTwo.phk_bound_support
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T14:52:26.56248+00:00
-- url     : https://prove2.me/theorems/71ba7f29-abda-5b42-a5ec-82f84e473788
-- title:
--   GJTwo: phk bound support
-- statement:
--   The GJTwo construction uses the phk bound support property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/KernelBoundedCompactSupport.lean#L153-L234
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/KernelBoundedCompactSupport.lean#L153-L234

import Mathlib
import Definitions.hex_8f.hex_d6.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WhittakerFunctionalEquationAdditive
import Definitions.hex_88.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Row1
import Definitions.hex_f6.hex_52.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KernelBoundedCompactSupport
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
open GlobalTheory.CompanionTheory.GJTwo GlobalTheory.CompanionTheory.GJTwo.PhkS

theorem GlobalTheory.CompanionTheory.GJTwo.phk_bound_support :
    (ForS fun F _ _ _ _ _ _ ψ => ∀ Φ : Matrix (Fin 2) (Fin 2) F → ℂ, SB2 Φ →
  ∃ A R : ℝ, 0 ≤ A ∧ ∀ r₂ : Fin 2 → F, r₂ 1 ≠ 0 → ∀ t : F, ‖phk ψ Φ t r₂‖ ≤ A ∧
    (phk ψ Φ t r₂ ≠ 0 → (modulus (r₂ 1 * t) : ℝ) ≤ R ∧ (modulus (r₂ 0 * t + (r₂ 1)⁻¹) : ℝ) ≤ R) ∧
    (R < GlobalTheory.CompanionTheory.GJTwo.mx r₂ → phk ψ Φ t r₂ = 0)) := by sorry
