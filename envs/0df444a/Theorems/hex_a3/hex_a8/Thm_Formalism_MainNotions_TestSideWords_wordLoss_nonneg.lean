-- Prove2me | Theorems.hex_a3.hex_a8.Thm_Formalism_MainNotions_TestSideWords_wordLoss_nonneg
-- name    : Formalism.MainNotions.TestSideWords.wordLoss_nonneg
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-09T19:11:34.576876+00:00
-- url     : https://prove2.me/theorems/a3a8693e-aa7a-534a-adf1-423b8241ba84
-- title:
--   Test Side Words: word Loss nonneg
-- statement:
--   The Test Side Words construction uses the word Loss nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/TwistedSubstitution/WordLossNonneg.lean#L61-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/TwistedSubstitution/WordLossNonneg.lean#L61-L68

import Definitions.hex_55.hex_8c.Def_Formalism_SharpRestriction_GrowthBounds_TwistedSubstitution_MemAtDZeroIff
import Definitions.hex_0d.hex_7e.Def_Formalism_SharpRestriction_GrowthBounds_TwistedSubstitution_WordLossNonneg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.TestSideWords
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting

theorem Formalism.MainNotions.TestSideWords.wordLoss_nonneg {n' r k : ℕ} [NeZero n'] (Fr : Frames n' r) (l : List (Fin n' × (Fin k × Fin k))) (jz : ℤ)
    (u : ℕ) : 0 ≤ wordLoss Fr l jz u := by sorry
