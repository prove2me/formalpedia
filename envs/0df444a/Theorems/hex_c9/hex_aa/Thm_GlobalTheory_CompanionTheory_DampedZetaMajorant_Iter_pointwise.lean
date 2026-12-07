-- Prove2me | Theorems.hex_c9.hex_aa.Thm_GlobalTheory_CompanionTheory_DampedZetaMajorant_Iter_pointwise
-- name    : GlobalTheory.CompanionTheory.DampedZetaMajorant.Iter.pointwise
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T14:51:54.463109+00:00
-- url     : https://prove2.me/theorems/c9aa53e0-d320-5d66-b148-00a78cf50cea
-- title:
--   Iter: pointwise
-- statement:
--   The Iter construction uses the pointwise property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ZetaIntegrandEqIteratedIntegral.lean#L111-L139
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ZetaIntegrandEqIteratedIntegral.lean#L111-L139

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
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]

theorem GlobalTheory.CompanionTheory.DampedZetaMajorant.Iter.pointwise (ψ : AddChar F Circle) (ν' : Fˣ →* ℂˣ) (φ₀ φ : (Fin 2 → F) → ℂ)
    (V : GL (Fin 2) F → ℂ) (s : ℂ)
    (hV : ∀ x g, V (uni2 x * g) = ((ψ⁻¹ x : Circle) : ℂ) * V g)
    (p : Fˣ × Fˣ × GL (Fin 2) F) (hp : p.2.2 ∈ K2 F) (t : Fˣ) (x : F) :
    ((wR p : ℝ) : ℂ) * (Jm φ₀ φ V ν' s ∘ Th) (t, uni2 x * hI p) =
      (((ν'⁻¹ (GeneralLinearGroup.det (hI p)) : ℂˣ) : ℂ) * mp (GeneralLinearGroup.det (hI p)) (1 / 2) *
          V (hI p) * φ (e2r (hI p)) * mp p.1 (s - 1) * mp p.2.1 (2 * s)) *
        ((((ν' t)⁻¹ * ν'⁻¹ t : ℂˣ) : ℂ) * mp t 1 *
          (φ₀ (![(t : F), t * x] ᵥ* (hI p : Matrix (Fin 2) (Fin 2) F)) * (ψ (-x) : ℂ))) := by sorry
