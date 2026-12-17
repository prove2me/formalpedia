-- Prove2me | Theorems.hex_93.hex_b7.Thm_Sublemma_OEIS_oeis_a243516
-- name    : Sublemma.OEIS.oeis_a243516
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-17T12:33:44.39291+00:00
-- url     : https://prove2.me/theorems/93b74b1b-997a-548d-8e16-4ab0cf8fc197
-- title:
--   Generating function and closed form for OEIS A243516
-- statement:
--   # Generating function and closed form for OEIS A243516
--
--   Source: https://oeis.org/A243516
--
--   The state records the greatest letter seen and the previous two letters.
--   Before the first choice, the actual first letter is zero and the state
--   repeats it once so that no three-letter restriction applies yet. Each
--   subsequent choice allows an old letter or the next new one, subject to
--   the consecutive-pattern rule.
-- source:
--   https://oeis.org/A243516

import Mathlib.RingTheory.PowerSeries.Basic
import Definitions.hex_80.hex_2c.Def_Sublemma_Rem_oeis_a243516

set_option autoImplicit false

open Problem
open PowerSeries

namespace Sublemma.OEIS
theorem oeis_a243516 :
    ((1 - X) ^ 2 * (1 - 2 * X) * (1 - 3 * X) * (1 - 4 * X) * (1 - 6 * X) * PowerSeries.mk (fun n => (a n : ℤ)) =
      X * (3 - 46 * X + 258 * X ^ 2 - 655 * X ^ 3 + 739 * X ^ 4 - 288 * X ^ 5)) ∧
    (∀ n : ℕ, 1 ≤ n → 1800 * a n = 2722 + 675 * 2 ^ n + 25 * 2 ^ (1 + 2 * n) +
      50 * 3 ^ (1 + n) + 2 ^ n * 3 ^ (1 + n) + 660 * n) := by sorry
end Sublemma.OEIS
