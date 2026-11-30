-- Prove2me | Theorems.hex_5c.hex_a3.Thm_Formalism_MainNotions_LemmaBAlt_antitone_of_append
-- name    : Formalism.MainNotions.LemmaBAlt.antitone_of_append
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T20:17:23.852443+00:00
-- url     : https://prove2.me/theorems/5ca3644c-2294-5bd9-9c7a-0b6ce4c457f3
-- title:
--   Lemma BAlt: antitone of append
-- statement:
--   The Lemma BAlt construction uses the antitone of append property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/AntitoneOfAppend.lean#L118-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/AntitoneOfAppend.lean#L118-L129

import Definitions.hex_7e.hex_61.Def_Formalism_SharpRestriction_GrowthBounds_StatementOfDegreeAndBound
import Definitions.hex_71.hex_7a.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_AntitoneOfAppend
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
open Formalism Formalism.MainNotions Formalism.MainNotions.LemmaBAlt

theorem Formalism.MainNotions.LemmaBAlt.antitone_of_append {r K : ℕ} (n1 : Fin r → ℤ) (k1 : Fin K → ℤ) (h : Antitone (Fin.append n1 k1)) :
    Antitone n1 ∧ Antitone k1 := by sorry
