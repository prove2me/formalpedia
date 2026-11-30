-- Prove2me | Theorems.hex_80.hex_fa.Thm_Formalism_MainNotions_LemmaBAlt_antitone_append
-- name    : Formalism.MainNotions.LemmaBAlt.antitone_append
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T20:17:24.133454+00:00
-- url     : https://prove2.me/theorems/80fa1720-1468-596a-8439-bc4d2ab0da31
-- title:
--   Lemma BAlt: antitone append
-- statement:
--   The Lemma BAlt construction uses the antitone append property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/AntitoneOfAppend.lean#L98-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/AntitoneOfAppend.lean#L98-L116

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

theorem Formalism.MainNotions.LemmaBAlt.antitone_append {r K : ℕ} [NeZero r] [NeZero K] (n1 : Fin r → ℤ) (k1 : Fin K → ℤ) (h1 : Antitone n1)
    (h2 : Antitone k1) (hm : k1 0 ≤ n1 (lastIdx r)) : Antitone (Fin.append n1 k1) := by sorry
