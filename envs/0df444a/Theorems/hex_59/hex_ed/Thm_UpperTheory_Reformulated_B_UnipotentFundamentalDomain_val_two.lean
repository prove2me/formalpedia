-- Prove2me | Theorems.hex_59.hex_ed.Thm_UpperTheory_Reformulated_B_UnipotentFundamentalDomain_val_two
-- name    : UpperTheory.Reformulated.B.UnipotentFundamentalDomain.val_two
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T02:25:50.400253+00:00
-- url     : https://prove2.me/theorems/59ed4c11-2811-4aed-af14-bd1cba628f48
-- title:
--   Unipotent Fundamental Domain: val two
-- statement:
--   The Unipotent Fundamental Domain construction uses the val two property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/UnipotentFundamentalDomain.lean#L3-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/UnipotentFundamentalDomain.lean#L3-L106

import Mathlib
import Definitions.hex_54.hex_be.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_UnipotentFundamentalDomain
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem UpperTheory.Reformulated.B.UnipotentFundamentalDomain.val_two :
    ∀ (K : Type) [inst : Field K] [inst_1 : NumberField K],
    Module.finrank ℚ K ≤ (2 : ℕ) →
      ∀ (P Q : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K)),
        P ≠ Q →
          Ideal.under ℤ P.asIdeal = Ideal.under ℤ Q.asIdeal →
            (Valued.v : IsDedekindDomain.HeightOneSpectrum.adicCompletion K P → WithZero (Multiplicative ℤ))
                (↑((Ideal.absNorm : Ideal (NumberField.RingOfIntegers K) → ℕ) P.asIdeal) :
                  IsDedekindDomain.HeightOneSpectrum.adicCompletion K P) =
              WithZero.exp (-1 : ℤ) := by sorry
