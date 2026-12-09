-- Prove2me | Theorems.hex_c5.hex_23.Thm_Formalism_MainNotions_TestSideWords_memAt_of_wordConditionAt
-- name    : Formalism.MainNotions.TestSideWords.memAt_of_wordConditionAt
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-09T00:27:18.695347+00:00
-- url     : https://prove2.me/theorems/c5238f82-3f65-5df0-8134-575c17f4df18
-- title:
--   Test Side Words: mem At of word Condition At
-- statement:
--   The Test Side Words construction uses the mem At of word Condition At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/TwistedSubstitution/MemRed.lean#L40-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/TwistedSubstitution/MemRed.lean#L40-L64

import Definitions.hex_cd.hex_5d.Def_Formalism_SharpRestriction_GrowthBounds_TwistedSubstitution_MemLin
import Definitions.hex_eb.hex_49.Def_Formalism_SharpRestriction_GrowthBounds_TwistedSubstitution_MemRed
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

theorem Formalism.MainNotions.TestSideWords.memAt_of_wordConditionAt (C CLa : ℝ) (h5 : Lemma5aAt C CLa) (hW : WordConditionAt C CLa) : MemStep C CLa := by sorry
