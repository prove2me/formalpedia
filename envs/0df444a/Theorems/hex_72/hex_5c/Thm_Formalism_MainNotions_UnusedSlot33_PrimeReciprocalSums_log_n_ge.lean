-- Prove2me | Theorems.hex_72.hex_5c.Thm_Formalism_MainNotions_UnusedSlot33_PrimeReciprocalSums_log_n_ge
-- name    : Formalism.MainNotions.UnusedSlot33.PrimeReciprocalSums.log_n_ge
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T13:02:21.739352+00:00
-- url     : https://prove2.me/theorems/725cf3bd-f39e-5d68-9435-5d4ba8e04f3c
-- title:
--   Prime Reciprocal Sums: log n ge
-- statement:
--   The Prime Reciprocal Sums construction uses the log n ge property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/GlobalRankLatticeProofs/GenericFramesLetters.lean#L507-L518
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/GlobalRankLatticeProofs/GenericFramesLetters.lean#L507-L518

import Mathlib
import Definitions.hex_b8.hex_0e.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_SecondPropositionEveryLocalisation
import Definitions.hex_3d.hex_9d.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_GenericFramesLetters
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot33
open Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory Formalism.TwoAdicCyclotomicDecomposition
open Formalism.MainNotions.UnusedSlot33.SlopeTestRemainingChoices
open Formalism.MainNotions.UnusedSlot33.PrimeReciprocalSums

theorem Formalism.MainNotions.UnusedSlot33.PrimeReciprocalSums.log_n_ge (e : ℕ) (he : 2 ≤ e) :
    2 * Real.log 2 ≤ Real.log ((2 ^ e : ℕ) : ℝ) := by sorry
