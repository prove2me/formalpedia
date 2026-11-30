-- Prove2me | Theorems.hex_5e.hex_50.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_sum_padicValNat_window_le
-- name    : Formalism.MainNotions.N.FrobeniusPowerSeries.sum_padicValNat_window_le
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T10:22:15.264882+00:00
-- url     : https://prove2.me/theorems/5e5083bc-6393-4000-8e2f-bcdf3f26fe49
-- title:
--   Frobenius Power Series: sum padic Val Nat window le
-- statement:
--   The Frobenius Power Series construction uses the sum padic Val Nat window le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/ExistsSumPadicValIntWindowEq.lean#L110-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/ExistsSumPadicValIntWindowEq.lean#L110-L117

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

theorem Formalism.MainNotions.N.FrobeniusPowerSeries.sum_padicValNat_window_le (l : ℕ) [hp : Fact l.Prime] (m S : ℕ) :
    ((∑ j ∈ range S, padicValNat l (m + 1 + j) : ℕ) : ℝ) ≤
      S / ((l : ℝ) - 1) + Real.logb l ((m + S : ℕ) : ℝ) := by sorry
