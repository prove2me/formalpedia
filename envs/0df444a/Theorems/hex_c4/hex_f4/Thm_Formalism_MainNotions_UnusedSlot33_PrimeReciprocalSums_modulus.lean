-- Prove2me | Theorems.hex_c4.hex_f4.Thm_Formalism_MainNotions_UnusedSlot33_PrimeReciprocalSums_modulus
-- name    : Formalism.MainNotions.UnusedSlot33.PrimeReciprocalSums.modulus
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T20:50:53.250229+00:00
-- url     : https://prove2.me/theorems/c4f4515a-2e3b-5954-9a42-3430f9a6ad39
-- title:
--   Prime Reciprocal Sums: modulus
-- statement:
--   The Prime Reciprocal Sums construction uses the modulus property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/GlobalRankLatticeProofs/GenericFramesLetters.lean#L475-L505
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/GlobalRankLatticeProofs/GenericFramesLetters.lean#L475-L505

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

theorem Formalism.MainNotions.UnusedSlot33.PrimeReciprocalSums.modulus (e : ℕ) (J : ℝ) (hJ : 1 ≤ J) :
    ∃ m : ℕ, 4 ≤ m ∧ m ≤ 4 * 2 ^ e ∧ 4 * ((2 ^ e : ℕ) : ℝ) ≤ m * J ∧
      ∀ l : ℕ, l.Prime → l ≠ 2 → (ordH (hOf e l) : ℝ) ≤ J →
        (l % m = 1 ∨ (l + 1) % m = 0) := by sorry
