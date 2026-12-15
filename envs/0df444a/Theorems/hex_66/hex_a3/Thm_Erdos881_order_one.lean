-- Prove2me | Theorems.hex_66.hex_a3.Thm_Erdos881_order_one
-- name    : Erdos881.order_one
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T19:30:19.622543+00:00
-- url     : https://prove2.me/theorems/66a35d42-1b19-5190-9dbe-67c0b9c61351
-- title:
--   The answer is yes for k = 1
-- statement:
--   **The answer is yes for `k = 1`**, even without minimality. A basis of order `1` contains every `n ≥ N`; delete the multiples of `4` above `N`. Every large `n` is `x + y` with `x ∈ {M, M + 1}`, `M = 4N + 1`, and `y = n - x` chosen not divisible by `4`.
--
--   _Role:_ a step towards Erdős Problem 881 (erdosproblems.com/881), which others settled in December 2026 (yes for k ≤ 2, no for k ≥ 3); this formalises the k = 1 case and the private-target reduction. The precise statement is the Lean statement.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/5700d4418ce6c88fe01de4c2b3ab259c57c3ebc9/Problem881/Erdos881/Basic.lean#L133-L160

import Mathlib
import Definitions.hex_0a.hex_d2.Def_E881_Basic

open Filter
open Erdos881

theorem Erdos881.order_one (A : Set ℕ) (hA : IsAsymptoticAddBasisOfOrder A 1) :
    ∃ B : Set ℕ, B ⊆ A ∧ B.Infinite ∧ IsAsymptoticAddBasisOfOrder (A \ B) 2 := by sorry
