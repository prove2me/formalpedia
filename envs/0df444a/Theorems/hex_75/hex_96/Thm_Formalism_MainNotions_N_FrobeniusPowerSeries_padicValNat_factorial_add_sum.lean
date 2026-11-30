-- Prove2me | Theorems.hex_75.hex_96.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_padicValNat_factorial_add_sum
-- name    : Formalism.MainNotions.N.FrobeniusPowerSeries.padicValNat_factorial_add_sum
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T10:20:46.928801+00:00
-- url     : https://prove2.me/theorems/7596406c-49f7-4e1a-84f2-6ae41db50485
-- title:
--   Frobenius Power Series: padic Val Nat factorial add sum
-- statement:
--   The Frobenius Power Series construction uses the padic Val Nat factorial add sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/ExistsSumPadicValIntWindowEq.lean#L7-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/ExistsSumPadicValIntWindowEq.lean#L7-L19

import Mathlib
import Definitions.hex_0d.hex_de.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ExistsSumPadicValIntWindowEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.FrobeniusPowerSeries
open Finset

theorem Formalism.MainNotions.N.FrobeniusPowerSeries.padicValNat_factorial_add_sum (l : ℕ) [Fact l.Prime] (m S : ℕ) :
    padicValNat l m.factorial + ∑ j ∈ range S, padicValNat l (m + 1 + j) =
      padicValNat l (m + S).factorial := by sorry
