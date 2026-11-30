-- Prove2me | Theorems.hex_d9.hex_12.Thm_UpperTheory_Reformulated_B_Qh8_isCM_of_conj
-- name    : UpperTheory.Reformulated.B.Qh8.isCM_of_conj
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T02:20:57.45077+00:00
-- url     : https://prove2.me/theorems/d9122d76-83bd-4ab7-a0f6-fe8f7aff506f
-- title:
--   Qh8: is CM of conj
-- statement:
--   The Qh8 construction uses the is CM of conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/IsCMOfConj.lean#L3-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/IsCMOfConj.lean#L3-L63

import Mathlib
import Definitions.hex_0e.hex_a8.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_IsCMOfConj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem UpperTheory.Reformulated.B.Qh8.isCM_of_conj :
    ∀ (K : Type) [inst : Field K] [inst_1 : NumberField K]
    [NumberField.IsTotallyComplex K],
    (∀ (x : K), ∃ (y : K), ∀ (φ : K →+* ℂ), (φ : K → ℂ) y = (starRingEnd ℂ : ℂ → ℂ) ((φ : K → ℂ) x)) →
      NumberField.IsCMField K := by sorry
