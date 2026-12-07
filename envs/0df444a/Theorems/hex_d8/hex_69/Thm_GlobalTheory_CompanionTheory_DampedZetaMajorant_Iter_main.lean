-- Prove2me | Theorems.hex_d8.hex_69.Thm_GlobalTheory_CompanionTheory_DampedZetaMajorant_Iter_main
-- name    : GlobalTheory.CompanionTheory.DampedZetaMajorant.Iter.main
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T14:52:00.69849+00:00
-- url     : https://prove2.me/theorems/d8698f81-da38-535a-b7b6-c5efb8262e39
-- title:
--   Iter: main
-- statement:
--   The Iter construction uses the main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ZetaIntegrandEqIteratedIntegral.lean#L143-L151
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ZetaIntegrandEqIteratedIntegral.lean#L143-L151

import Mathlib
import Definitions.hex_8f.hex_d6.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WhittakerFunctionalEquationAdditive
import Definitions.hex_60.hex_10.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Th
import Definitions.hex_5f.hex_12.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ZetaIntegrandEqIteratedIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData GlobalTheory.CompanionTheory.DampedZetaMajorant
open scoped ValuativeRel
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.DampedZetaMajorant GlobalTheory.CompanionTheory.DampedZetaMajorant.Iter

theorem GlobalTheory.CompanionTheory.DampedZetaMajorant.Iter.main : ForS fun F _ _ _ _ _ _ ψ => ∀ (ν' : Fˣ →* ℂˣ) (φ₀ φ : (Fin 2 → F) → ℂ) (V : GL (Fin 2) F → ℂ) (s : ℂ),
    (∀ x g, V (uni2 x * g) = ((ψ⁻¹ x : Circle) : ℂ) * V g) →
    ∀ p : Fˣ × Fˣ × GL (Fin 2) F, p.2.2 ∈ K2 F →
      z2I (W2 ψ ν' ν'⁻¹ φ₀) V φ s p =
        ∫ t : Fˣ, ∫ x, (wR p : ℂ) * (Jm φ₀ φ V ν' s ∘ Th) (t, uni2 x * hI p) ∂selfDualMeasure ψ ∂multHaar F := by sorry
