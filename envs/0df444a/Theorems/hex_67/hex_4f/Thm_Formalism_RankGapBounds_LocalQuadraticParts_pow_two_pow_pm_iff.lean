-- Prove2me | Theorems.hex_67.hex_4f.Thm_Formalism_RankGapBounds_LocalQuadraticParts_pow_two_pow_pm_iff
-- name    : Formalism.RankGapBounds.LocalQuadraticParts.pow_two_pow_pm_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-24T10:26:13.163637+00:00
-- url     : https://prove2.me/theorems/674f36b6-2a49-4763-ac0d-05bcd9ce716b
-- title:
--   Local Quadratic Parts: pow two pow pm iff
-- statement:
--   The Local Quadratic Parts construction uses the pow two pow pm iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/RankGapBounds/RankGapProofs/FourNotDvdOddSqAddOne.lean#L58-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/RankGapBounds/RankGapProofs/FourNotDvdOddSqAddOne.lean#L58-L81

import Definitions.hex_ab.hex_50.Def_Formalism_RankGapBounds_RandomSubsetCounterexample
import Definitions.hex_bb.hex_22.Def_Formalism_RankGapBounds_RankGapProofs_FourNotDvdOddSqAddOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.RankGapBounds Formalism.RankGapBounds.LocalQuadraticParts

theorem Formalism.RankGapBounds.LocalQuadraticParts.pow_two_pow_pm_iff (j : ℕ) : ∀ (x : ℤ), Odd x → ∀ m : ℕ, 1 ≤ m →
    (((2 : ℤ) ^ (m + j) ∣ x ^ (2 ^ j) - 1 ∨ (2 : ℤ) ^ (m + j) ∣ x ^ (2 ^ j) + 1) ↔
      ((2 : ℤ) ^ m ∣ x - 1 ∨ (2 : ℤ) ^ m ∣ x + 1)) := by sorry
