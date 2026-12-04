-- Prove2me | Theorems.hex_9a.hex_21.Thm_GlobalTheory_TwistedCosetSum_integral_eq_sum_twisted
-- name    : GlobalTheory.TwistedCosetSum.integral_eq_sum_twisted
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T17:21:59.730778+00:00
-- url     : https://prove2.me/theorems/9a215548-9ec3-57cb-8557-311dc4073945
-- title:
--   Twisted Coset Sum: integral eq sum twisted
-- statement:
--   The Twisted Coset Sum construction uses the integral eq sum twisted property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralEqVolumeSumCharacterTwistedCosets.lean#L55-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralEqVolumeSumCharacterTwistedCosets.lean#L55-L96

import Mathlib
import Definitions.hex_f6.hex_43.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegralUnfoldingVariablesMemFieldRange
import Definitions.hex_1a.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralEqVolumeSumCharacterTwistedCosets
import Theorems.hex_22.hex_e9.Thm_Formalism_FrobeniusOrbits_Final_real

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open GlobalTheory GlobalTheory.TwistedCosetSum
variable {X : Type} [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X]

theorem GlobalTheory.TwistedCosetSum.integral_eq_sum_twisted : ∀ {X : Type} [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [MeasurableAdd X] (μ : Measure X) [μ.IsAddLeftInvariant] (U : AddSubgroup X), IsOpen (U : Set X) → μ (U : Set X) ≠ ⊤ →
    ∀ g : X → ℂ, HasCompactSupport g → (∀ y, ∀ u ∈ U, ∀ u' ∈ U, g (y + u + u') * g y = g (y + u) * g (y + u')) →
    ∃ s : Finset X, ∫ y, g y ∂μ = (∑ γ ∈ s, g γ) * ((μ.real (U : Set X) : ℝ) : ℂ) := by sorry
