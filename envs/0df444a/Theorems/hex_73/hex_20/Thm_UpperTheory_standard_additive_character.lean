-- Prove2me | Theorems.hex_73.hex_20.Thm_UpperTheory_standard_additive_character
-- name    : UpperTheory.standard_additive_character
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T02:32:58.587125+00:00
-- url     : https://prove2.me/theorems/73203e80-345a-4822-8a5f-54580cc9a7f7
-- title:
--   Upper Theory: standard additive character
-- statement:
--   The Upper Theory construction uses the standard additive character property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/StandardAdditiveCharacter.lean#L188-L265
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/StandardAdditiveCharacter.lean#L188-L265

import Mathlib
import Definitions.hex_0f.hex_1a.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_StandardAdditiveCharacter
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology
open scoped nonZeroDivisors
open UpperTheory.TraceAwayCharacter

theorem UpperTheory.standard_additive_character :
    ∀ (F : Type) [Field F] [NumberField F] (ψ : AddChar (NumberField.AdeleRing (NumberField.RingOfIntegers F) F) ℂ),
        Continuous ψ →
        (∀ x : F, ψ (algebraMap F (NumberField.AdeleRing (NumberField.RingOfIntegers F) F) x) = 1) →
        (∀ a : NumberField.AdeleRing (NumberField.RingOfIntegers F) F, a.2 = 0 →
          ψ a = Complex.exp (-(2 * Real.pi * Complex.I) *
            (Algebra.trace ℝ (NumberField.mixedEmbedding.mixedSpace F)
              (NumberField.InfiniteAdeleRing.ringEquiv_mixedSpace F a.1) : ℝ))) →
        ∀ v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F),
          ∃ a : NumberField.AdeleRing (NumberField.RingOfIntegers F) F,
            a.1 = 0 ∧ (∀ u, u ≠ v → a.2 u = 0) ∧ ψ a ≠ 1 := by sorry
