-- Prove2me | Theorems.hex_4a.hex_e3.Thm_UpperTheory_N_Num_natLog_le_logb
-- name    : UpperTheory.N.Num.natLog_le_logb
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T00:32:00.208736+00:00
-- url     : https://prove2.me/theorems/4ae3c50a-e125-5e14-8d82-7bf99a0e5686
-- title:
--   Num: nat Log le logb
-- statement:
--   The Num construction uses the nat Log le logb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ResidueCharacters/NumBounds.lean#L24-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ResidueCharacters/NumBounds.lean#L24-L31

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

theorem UpperTheory.N.Num.natLog_le_logb (hl : 2 ≤ l) {n : ℕ} {y : ℝ} (hy : 1 ≤ y) (hn : (n : ℝ) ≤ y) :
    (Nat.log l n : ℝ) ≤ Real.logb l y := by sorry
