-- Prove2me | Theorems.hex_9f.hex_4f.Thm_KStar_Choice_isLevelPair_least
-- name    : KStar.Choice.isLevelPair_least
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T01:48:09.740165+00:00
-- url     : https://prove2.me/theorems/9f4febe6-9fa9-4d30-b5eb-5cc1cd3487a5
-- title:
--   Choice: is Level Pair least
-- statement:
--   The Choice construction uses the is Level Pair least property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/ClassNumberBounds/HeckeCharacterChoice/LevelEqThreeFiveIff.lean#L43-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/ClassNumberBounds/HeckeCharacterChoice/LevelEqThreeFiveIff.lean#L43-L68

import Mathlib
import Definitions.hex_f6.hex_e5.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_HeckeCharacterChoice_LevelEqThreeFiveIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open KStar KStar.Choice

theorem KStar.Choice.isLevelPair_least {N : ℕ} (hN : N ≠ 0) :
    IsLevelPair N (levelFst N) (levelSnd N) ∧ levelSnd' N = levelSnd N ∧
      levelSnd N < 4 * max N 2 ∧
      ∀ a b, IsLevelPair N a b → levelFst N ≤ a ∧ levelSnd N ≤ b := by sorry
