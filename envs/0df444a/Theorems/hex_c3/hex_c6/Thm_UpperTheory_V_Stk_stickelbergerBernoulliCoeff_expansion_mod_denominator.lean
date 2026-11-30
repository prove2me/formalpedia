-- Prove2me | Theorems.hex_c3.hex_c6.Thm_UpperTheory_V_Stk_stickelbergerBernoulliCoeff_expansion_mod_denominator
-- name    : UpperTheory.V.Stk.stickelbergerBernoulliCoeff_expansion_mod_denominator
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T11:37:38.02758+00:00
-- url     : https://prove2.me/theorems/c3c640a0-1b4e-4bec-b449-6e03e61b7cf7
-- title:
--   Stk: stickelberger Bernoulli Coeff expansion mod denominator
-- statement:
--   The Stk construction uses the stickelberger Bernoulli Coeff expansion mod denominator property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/StickelbergerElements/StickelbergerBernoulliCoeffExpansionModDenominat.lean#L7-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/StickelbergerElements/StickelbergerBernoulliCoeffExpansionModDenominat.lean#L7-L46

import Definitions.hex_56.hex_03.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_StickelbergerElements_SamePrimesMulPow
import Definitions.hex_92.hex_2d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_BernoulliNumbers_Expand
import Definitions.hex_e2.hex_a8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_BernoulliNumbers_Primden
import Definitions.hex_af.hex_06.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_StickelbergerElements_StickelbergerBernoulliCoeffExpansionModDenominat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset UpperTheory.V.Bern UpperTheory.V.Stk

theorem UpperTheory.V.Stk.stickelbergerBernoulliCoeff_expansion_mod_denominator :
    ∀ (M e b : ℕ), 0 < M → ∃ z : ℤ,
      bcoef M (e + 1) b / ((e + 1 : ℕ) : ℚ) =
        (b : ℚ) ^ (e + 1) / (((e + 1 : ℕ) : ℚ) * M) - (b : ℚ) ^ e / 2 + 2 * (M : ℚ) / (dk (e + 1) : ℚ) * z := by sorry
