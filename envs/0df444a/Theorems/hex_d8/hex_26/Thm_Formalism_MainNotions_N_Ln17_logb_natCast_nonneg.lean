-- Prove2me | Theorems.hex_d8.hex_26.Thm_Formalism_MainNotions_N_Ln17_logb_natCast_nonneg
-- name    : Formalism.MainNotions.N.Ln17.logb_natCast_nonneg
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T09:32:08.416346+00:00
-- url     : https://prove2.me/theorems/d826e875-bd27-54c2-8d46-1ea9557c7a9e
-- title:
--   Ln17: logb nat Cast nonneg
-- statement:
--   The Ln17 construction uses the logb nat Cast nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/SumPadicValIntWindowLe.lean#L100-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/SumPadicValIntWindowLe.lean#L100-L103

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

theorem Formalism.MainNotions.N.Ln17.logb_natCast_nonneg (l : ℕ) (hl : (1 : ℝ) < l) (N : ℕ) : 0 ≤ Real.logb l (N : ℝ) := by sorry
