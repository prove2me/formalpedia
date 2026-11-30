-- Prove2me | Theorems.hex_8a.hex_65.Thm_PositivityTheory_HtPt_Ra_carry
-- name    : PositivityTheory.HtPt.Ra.carry
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T23:27:03.326265+00:00
-- url     : https://prove2.me/theorems/8a65989b-8ff0-4b98-b55f-1d03d62746b2
-- title:
--   Ra: carry
-- statement:
--   The Ra construction uses the carry property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/RaCarry.lean#L8-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/RaCarry.lean#L8-L88

import Mathlib
import Definitions.hex_63.hex_fd.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_RaCarry
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix TensorProduct
open Matrix
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Ra

theorem PositivityTheory.HtPt.Ra.carry : ∀ (p f : ℕ), 2 ≤ p → 0 < f → ∀ (y : ℕ → NNReal), (∀ n, y (n + f) = y n) → (∀ n, y n ≤ 1) → (∀ n, y n ^ p ≤ y (n + 1)) → ∀ (e : Fin f → ℕ) (j : ℕ), 2 ≤ ∑ n, e n → (∑ n : Fin f, e n * p ^ (n : ℕ)) ≡ p ^ (j + 1) [MOD (p ^ f - 1)] → ∏ n : Fin f, y n ^ e n ≤ y j ^ p := by sorry
