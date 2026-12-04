-- Prove2me | Theorems.hex_50.hex_86.Thm_P2M_GroundTheory_Heights__Theta_FourPieces_adelicFourierInversion_P__953ecbfe1b8e
-- name    : P2M_GroundTheory_Heights__Theta_FourPieces_adelicFourierInversion_P__953ecbfe1b8e
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T05:52:38.953723+00:00
-- url     : https://prove2.me/theorems/5086a011-ea94-5dd7-933f-d79aefee84c0
-- title:
--   P2 M Ground Theory Heights  Theta Four Pieces adelic Fourier Inversion P  953ecbfe1b8e: P2 M Ground Theory Heights  Theta Four Pieces adelic Fourier Inversion P  953ecbfe1b8e
-- statement:
--   The P2 M Ground Theory Heights  Theta Four Pieces adelic Fourier Inversion P  953ecbfe1b8e construction uses the P2 M Ground Theory Heights  Theta Four Pieces adelic Fourier Inversion P  953ecbfe1b8e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/Weil/PartialFourierCoordinates.lean#L220-L253
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/Weil/PartialFourierCoordinates.lean#L220-L253

import Mathlib
import Definitions.hex_59.hex_16.Def_GroundTheory_HeightsAndTheta_Theta_Weil_PartialFourierTheta
import Definitions.hex_89.hex_18.Def_GroundTheory_HeightsAndTheta_Theta_AdelicFourier
import Definitions.hex_5e.hex_83.Def_GroundTheory_HeightsAndTheta_Theta_Weil_PartialFourierCoordinates
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Theta
open GroundTheory.Global GroundTheory.Automorphic.GJMatrix NumberField NumberField.mixedEmbedding MeasureTheory
  TensorProduct Module
open scoped NumberField.AdeleRing SchwartzMap
noncomputable section
set_option linter.unusedSectionVars false
variable {K W P₁ P₂ Q₁ Q₂ : Type*} [Field K] [NumberField K] [AddCommGroup W] [Module K W]
  [AddCommGroup P₁] [Module K P₁] [AddCommGroup P₂] [Module K P₂]
  [AddCommGroup Q₁] [Module K Q₁] [AddCommGroup Q₂] [Module K Q₂]
  {ω : LinearMap.BilinForm K W}

theorem P2M_GroundTheory_Heights__Theta_FourPieces_adelicFourierInversion_P__953ecbfe1b8e [FiniteDimensional K P₂] [FiniteDimensional K Q₂]
    (hω : ω.Nondegenerate) (F : FourPieces ω P₁ P₂ Q₁ Q₂) {ψ : AddChar 𝔸[K] Circle} {ξ : K}
    (hξ : ξ ≠ 0) (hψ : ∀ x, ψ x = adelicChar K (algebraMap K 𝔸[K] ξ * x))
    {f : AdelicPoints K P₂ → ℂ} (hf : f ∈ schwartzBruhatPoints K P₂) (p₂ : AdelicPoints K P₂) :
    ∫ q, (∫ p, f p * (ψ (F.adelicPairing₂ p q) : ℂ) ∂adelicPointsMeasure K P₂) *
        (ψ (-F.adelicPairing₂ p₂ q) : ℂ) ∂adelicPointsMeasure K Q₂ = f p₂ := by sorry

alias «GroundTheory».«Heights₂».«Theta».«FourPieces».«adelicFourierInversion_P₂» := P2M_GroundTheory_Heights__Theta_FourPieces_adelicFourierInversion_P__953ecbfe1b8e
