-- Prove2me | Theorems.hex_4c.hex_47.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_Aa_cut_le
-- name    : Formalism.MainNotions.N.FrobeniusPowerSeries.Aa_cut_le
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T17:46:42.271417+00:00
-- url     : https://prove2.me/theorems/4c47991f-4b94-4915-ae36-b6cccd6e9be6
-- title:
--   Frobenius Power Series: Aa cut le
-- statement:
--   The Frobenius Power Series construction uses the Aa cut le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/TsumThree.lean#L248-L295
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/TsumThree.lean#L248-L295

import Mathlib
import Definitions.hex_7c.hex_c6.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_InvSubOneSqLeInv
import Definitions.hex_ef.hex_6b.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_TsumThree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.FrobeniusPowerSeries
set_option maxHeartbeats 800000

theorem Formalism.MainNotions.N.FrobeniusPowerSeries.Aa_cut_le (l : ℕ) (hl : 11 ≤ l) (h w S η H H₁ H₂ : ℕ) (hη : η + 1 ≤ h)
    (hH : H ≤ h + η) (hH₁ : H₁ ≤ h + η) (hH₂ : H₂ ≤ w + S + η) (s A : ℝ)
    (hs : s ≤ ((H₁ : ℝ) + cW l H + 3) + ((H₂ : ℝ) + cW l H + 3) / ((l : ℝ) - 1) +
      ((H : ℝ) + cW l H + 3) / (((l : ℝ) - 1) * ((l : ℝ) - 2)))
    (hA : A ≤ s / ((l : ℝ) - 1) + 1) :
    A ≤ (H₁ : ℝ) / l + 2 * Sg l h w S η := by sorry
