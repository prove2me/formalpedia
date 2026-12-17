-- Prove2me | Theorems.hex_d2.hex_78.Thm_Sublemma_OEIS_oeis_a378259
-- name    : Sublemma.OEIS.oeis_a378259
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-17T12:35:03.662434+00:00
-- url     : https://prove2.me/theorems/d278137d-aa47-5efa-a3a6-1b8053ac51b8
-- title:
--   OEIS A378259
-- statement:
--   # OEIS A378259
--
--   The source uses `A(X) = ∑ n ≥ 1, a(n) X^n / 4^(n−1)`. Set
--   `B(X) = A(4X)/4`, whose coefficients are the integers `a(n)`.
--   The source's Möbius formula for `A(X²)/A(X)` gives `scaledRatio B`
--   after substituting `4X` and dividing by `4`. Multiplying by `B` gives
--   `A(16X²)/16`, encoded as `scaledSquareSubstitution B`.
--
--   Source: https://oeis.org/A378259
--   Credit: @wtho704
-- source:
--   https://oeis.org/A378259

import Mathlib
import Definitions.hex_c6.hex_27.Def_Sublemma_Rem_oeis_a378259

set_option autoImplicit false

open Problem
open PowerSeries

namespace Sublemma.OEIS
theorem oeis_a378259 : ∀ B : PowerSeries ℤ, constantCoeff B = 0 → coeff 1 B = 1 →
    B * scaledRatio B = scaledSquareSubstitution B → ∀ n : ℕ, 1 < n →
      ((coeff n B ≡ 2 [ZMOD 4]) ↔ specialIndex n) ∧
        (¬ specialIndex n → (4 : ℤ) ∣ coeff n B) := by sorry
end Sublemma.OEIS
