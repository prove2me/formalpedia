-- Prove2me | Theorems.hex_81.hex_25.Thm_UpperTheory_N_Num_logb_nonneg
-- name    : UpperTheory.N.Num.logb_nonneg
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T18:52:32.981863+00:00
-- url     : https://prove2.me/theorems/81257930-522d-4a7c-94cd-8d0cbaa258aa
-- title:
--   Num: logb nonneg
-- statement:
--   The Num construction uses the logb nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ResidueCharacters/NumBounds.lean#L12-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ResidueCharacters/NumBounds.lean#L12-L13

import Mathlib
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_d5.hex_cf.Def_Development_AutomorphicArithmetic_ResidueCharacters_NumBounds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions
open UpperTheory UpperTheory.N UpperTheory.N.Num
variable {l s : ℕ} {h : ℝ}

theorem UpperTheory.N.Num.logb_nonneg (hl : 2 ≤ l) (hh : 1 ≤ h) : 0 ≤ Real.logb l (2 * h) := by sorry
