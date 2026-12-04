-- Prove2me | Theorems.hex_af.hex_f7.Thm_PositivityTheory_RgHe_LowestKTypeUnitIntegral_isom_of
-- name    : PositivityTheory.RgHe.LowestKTypeUnitIntegral.isom_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T19:06:03.191757+00:00
-- url     : https://prove2.me/theorems/aff7efed-88db-5c40-9d94-2c0f3ddab7ba
-- title:
--   Lowest KType Unit Integral: isom of
-- statement:
--   The Lowest KType Unit Integral construction uses the isom of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/HolomorphicDiscreteSeries/LowestKTypeModels/ApplyNeZero.lean#L28-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/HolomorphicDiscreteSeries/LowestKTypeModels/ApplyNeZero.lean#L28-L49

import Definitions.hex_d8.hex_22.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_LowestKTypeModels_OfIntegralHolds
import Definitions.hex_2e.hex_08.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_LowestKTypeModels_ApplyNeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Finset
open scoped InnerProductSpace ComplexConjugate
open PositivityTheory PositivityTheory.RgHe PositivityTheory.RgHe.LowestKTypeUnitIntegral
open Formalism.REAL Formalism.MainNotions.S PositivityTheory.UnitaryDecomposition Formalism.MainNotions.BridgeCSchur
variable {n : ℕ}

theorem PositivityTheory.RgHe.LowestKTypeUnitIntegral.isom_of {ε' : Fin n → Bool} {H H' : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H'] {σ : Matrix (Fin n) (Fin n) ℂ → (H' →L[ℂ] H')}
    {ρ : UJ ε' → (H →L[ℂ] H)} (hU : IsURepOn (UJset ε') σ) (hirr : IsIrredOn (UJset ε') σ) (hρ : URep ρ)
    (j : H' →L[ℂ] H) (hj : ∀ h : UJ ε', ∀ x, j (σ (um h) x) = ρ h (j x)) :
    ∃ c : ℂ, ∀ x, ⟪j x, j x⟫_ℂ = c * ⟪x, x⟫_ℂ := by sorry
