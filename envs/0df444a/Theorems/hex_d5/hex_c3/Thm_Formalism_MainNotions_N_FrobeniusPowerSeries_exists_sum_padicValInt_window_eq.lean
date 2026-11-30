-- Prove2me | Theorems.hex_d5.hex_c3.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_exists_sum_padicValInt_window_eq
-- name    : Formalism.MainNotions.N.FrobeniusPowerSeries.exists_sum_padicValInt_window_eq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T10:20:42.305082+00:00
-- url     : https://prove2.me/theorems/d5c373b2-4e80-5a0f-8c26-1a35dfb91703
-- title:
--   Frobenius Power Series: exists sum padic Val Int window eq
-- statement:
--   The Frobenius Power Series construction uses the exists sum padic Val Int window eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/ExistsSumPadicValIntWindowEq.lean#L131-L164
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/ExistsSumPadicValIntWindowEq.lean#L131-L164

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

theorem Formalism.MainNotions.N.FrobeniusPowerSeries.exists_sum_padicValInt_window_eq (l : ℕ) (a : ℤ) (S N : ℕ)
    (ha : ∀ i ∈ Finset.Ico a (a + S), i ≠ 0 ∧ |i| ≤ (N : ℤ)) :
    ∃ m : ℕ, m + S ≤ N ∧ ∑ i ∈ Finset.Ico a (a + S), padicValInt l i =
      ∑ j ∈ range S, padicValNat l (m + 1 + j) := by sorry
