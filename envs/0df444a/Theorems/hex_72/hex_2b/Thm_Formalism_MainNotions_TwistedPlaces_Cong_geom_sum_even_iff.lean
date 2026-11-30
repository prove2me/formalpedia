-- Prove2me | Theorems.hex_72.hex_2b.Thm_Formalism_MainNotions_TwistedPlaces_Cong_geom_sum_even_iff
-- name    : Formalism.MainNotions.TwistedPlaces.Cong.geom_sum_even_iff
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T11:09:07.187611+00:00
-- url     : https://prove2.me/theorems/722b50a5-6222-4059-b724-7977f3570878
-- title:
--   Cong: geom sum even iff
-- statement:
--   The Cong construction uses the geom sum even iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ResidueCharacters/SumLogDivSqModPmOneLe.lean#L362-L370
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ResidueCharacters/SumLogDivSqModPmOneLe.lean#L362-L370

import Mathlib
import Definitions.hex_bb.hex_a0.Def_Development_AutomorphicArithmetic_ResidueCharacters_SumLogDivSqModPmOneLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.TwistedPlaces Formalism.MainNotions.TwistedPlaces.Cong

theorem Formalism.MainNotions.TwistedPlaces.Cong.geom_sum_even_iff (x : ℤ) (hx : Odd x) (n : ℕ) :
    Even (∑ i ∈ Finset.range n, x ^ i) ↔ Even n := by sorry
