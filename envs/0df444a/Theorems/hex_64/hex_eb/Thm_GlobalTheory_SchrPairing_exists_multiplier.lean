-- Prove2me | Theorems.hex_64.hex_eb.Thm_GlobalTheory_SchrPairing_exists_multiplier
-- name    : GlobalTheory.SchrPairing.exists_multiplier
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T05:29:10.964896+00:00
-- url     : https://prove2.me/theorems/64eb920d-4cd3-5ac6-9b00-355d56a70f99
-- title:
--   Schr Pairing: exists multiplier
-- statement:
--   The Schr Pairing construction uses the exists multiplier property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchrodingerPartialFourierIntertwine.lean#L29-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchrodingerPartialFourierIntertwine.lean#L29-L102

import Mathlib
import Definitions.hex_a6.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPairingStdP
import Definitions.hex_6d.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairRApply
import Definitions.hex_a6.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzFunctionalIntegralComm
import Definitions.hex_09.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzIntegralOfIntegrableBounds
import Definitions.hex_d3.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchrodingerActionContinuousStatement
import Definitions.hex_6c.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchrodingerSeminormPolynomialGrowthStatement
import Definitions.hex_06.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchrodingerPartialFourierIntertwine
import Theorems.hex_2e.hex_3b.Thm_Formalism_HermitianLattices_CumulantEstimateDefs_CumulantEstimates_inner
import Theorems.hex_73.hex_27.Thm_GlobalTheory_Orb_IsGroupCoord_pi

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped SchwartzMap
open GlobalTheory GlobalTheory.SchrPairing
open MeasureTheory
open scoped FourierTransform

theorem GlobalTheory.SchrPairing.exists_multiplier : ∀ {V U : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U] [MeasurableSpace U] [BorelSpace U]
    (P : V → V → ℝ), GlobalTheory.ArchUniq.IsPairing P → ∀ (Λ₁ Λ₂ : U →L[ℝ] V) (φ : SchwartzMap U ℂ) (f₀ : SchwartzMap V ℂ),
    ∃ f : SchwartzMap V ℂ, ∀ (ℓ : SchwartzMap V ℂ →L[ℂ] ℂ) (ξ : U),
      (∀ (s : U) (g : SchwartzMap V ℂ), ⇑g = GlobalTheory.ArchUniq.schrF P (Λ₁ s, Λ₂ s) ⇑f₀ →
        ℓ g = Complex.exp (2 * Real.pi * Complex.I * ((inner ℝ s ξ : ℝ) : ℂ)) * ℓ f₀) →
      ℓ f = φ ξ * ℓ f₀ := by sorry
