-- Prove2me | Theorems.hex_93.hex_d3.Thm_Sublemma_MO_mo_466218
-- name    : Sublemma.MO.mo_466218
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-17T03:00:56.078202+00:00
-- url     : https://prove2.me/theorems/93d3bbfd-d042-5820-b4e4-f28d313424d0
-- title:
--   Nonnegative diagonal of the difference between a resolvent and its square
-- statement:
--   # Nonnegative diagonal of the difference between a resolvent and its square
--
--   Source: user133281, MathOverflow question 466218.
--   https://mathoverflow.net/questions/466218
--   Original question text: CC BY-SA 4.0.
--   Credit: Cornelius Lytollis (@con123-gif), assisted by ChatGPT.
--   The generator has strictly positive off-diagonal entries and zero row sums.
--   The rate is positive. No stochasticity or invertibility hypothesis is added.
-- source:
--   https://mathoverflow.net/questions/466218

import Mathlib
import Definitions.hex_94.hex_30.Def_Sublemma_Rem_mo_466218

set_option autoImplicit false

open Problem
open scoped BigOperators
local notation "resolvent" => Problem.resolvent

namespace Sublemma.MO
theorem mo_466218 : ∀ n : ℕ, ∀ A : Matrix (Fin n) (Fin n) ℝ,
    (∀ i j, i ≠ j → 0 < A i j) → (∀ i, ∑ j, A i j = 0) →
    ∀ t : ℝ, 0 < t → ∀ i,
      0 ≤ (resolvent A t - (resolvent A t) ^ 2) i i := by sorry
end Sublemma.MO
