-- Prove2me | Theorems.hex_7a.hex_58.Thm_KStar_Choice_exists_isLevelPair
-- name    : KStar.Choice.exists_isLevelPair
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T13:10:43.747374+00:00
-- url     : https://prove2.me/theorems/7a584aac-b2a6-5cbf-8a42-13ee41b497cd
-- title:
--   Choice: exists is Level Pair
-- statement:
--   The Choice construction uses the exists is Level Pair property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/ClassNumberBounds/HeckeCharacterChoice/LevelEqThreeFiveIff.lean#L23-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/ClassNumberBounds/HeckeCharacterChoice/LevelEqThreeFiveIff.lean#L23-L41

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

theorem KStar.Choice.exists_isLevelPair {N : ℕ} (hN : N ≠ 0) :
    ∃ a b, IsLevelPair N a b ∧ b < 4 * max N 2 := by sorry
