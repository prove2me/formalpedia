-- Prove2me | Theorems.hex_b3.hex_07.Thm_UpperTheory_unramified_anti_invariant_local
-- name    : UpperTheory.unramified_anti_invariant_local
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T02:32:49.169794+00:00
-- url     : https://prove2.me/theorems/b307e2a0-0371-4fca-8dae-88cacc48b278
-- title:
--   Upper Theory: unramified anti invariant local
-- statement:
--   The Upper Theory construction uses the unramified anti invariant local property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/UnramifiedAntiInvariantLocal.lean#L5-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/UnramifiedAntiInvariantLocal.lean#L5-L70

import Mathlib
import Definitions.hex_bb.hex_94.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_UnramifiedAntiInvariantLocal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField

theorem UpperTheory.unramified_anti_invariant_local :
    ∀ {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E),
      Module.finrank F E = 2 →
      Algebra.Unramified (NumberField.RingOfIntegers F) (NumberField.RingOfIntegers E) →
      ∀ (ξ : E), ξ ≠ 0 → σ ξ = -ξ →
      ∀ (v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F)),
        ∃ (a b : NumberField.RingOfIntegers E) (n : NumberField.RingOfIntegers F),
          n ∉ v.asIdeal ∧ σ (a : E) = -(a : E) ∧ (a : E) * (b : E) = algebraMap F E (n : F) := by sorry
