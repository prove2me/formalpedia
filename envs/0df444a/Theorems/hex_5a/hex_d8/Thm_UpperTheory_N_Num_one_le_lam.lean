-- Prove2me | Theorems.hex_5a.hex_d8.Thm_UpperTheory_N_Num_one_le_lam
-- name    : UpperTheory.N.Num.one_le_lam
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T04:14:45.514955+00:00
-- url     : https://prove2.me/theorems/5ad84b46-b97b-4ad6-bac9-7d4fc351fda2
-- title:
--   Num: one le lam
-- statement:
--   The Num construction uses the one le lam property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ResidueCharacters/NumBounds.lean#L19-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ResidueCharacters/NumBounds.lean#L19-L22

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

theorem UpperTheory.N.Num.one_le_lam (hl : 2 ≤ l) (hh : 1 ≤ h) : 1 ≤ lam l s h := by sorry
