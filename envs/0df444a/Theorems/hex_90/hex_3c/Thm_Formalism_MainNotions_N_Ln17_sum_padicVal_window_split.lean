-- Prove2me | Theorems.hex_90.hex_3c.Thm_Formalism_MainNotions_N_Ln17_sum_padicVal_window_split
-- name    : Formalism.MainNotions.N.Ln17.sum_padicVal_window_split
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T09:32:11.078132+00:00
-- url     : https://prove2.me/theorems/903c75f3-2923-5306-a2f9-52cc931fe8b8
-- title:
--   Ln17: sum padic Val window split
-- statement:
--   The Ln17 construction uses the sum padic Val window split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/SumPadicValIntWindowLe.lean#L32-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/SumPadicValIntWindowLe.lean#L32-L49

import Mathlib
import Definitions.hex_33.hex_64.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ExistsGaloisExtendingAlgHom
import Definitions.hex_0d.hex_de.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ExistsSumPadicValIntWindowEq
import Definitions.hex_83.hex_57.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_SumPadicValIntWindowLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln17

theorem Formalism.MainNotions.N.Ln17.sum_padicVal_window_split (l : ℕ) (hl : 2 ≤ l) (m b : ℕ) :
    ∀ S : ℕ, m + S < l ^ b →
      (∑ j ∈ range S, padicValNat l (m + 1 + j)) + ∑ i ∈ Ico 1 b, m / l ^ i =
        ∑ i ∈ Ico 1 b, (m + S) / l ^ i := by sorry
