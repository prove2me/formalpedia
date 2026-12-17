-- Prove2me | Theorems.hex_76.hex_9d.Thm_Sublemma_OEIS_oeis_a327035
-- name    : Sublemma.OEIS.oeis_a327035
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-17T03:01:35.98835+00:00
-- url     : https://prove2.me/theorems/769dfe89-aa7c-587b-92d3-8f8d7a454f2c
-- title:
--   OEIS A327035
-- statement:
--   # OEIS A327035
--
--   An unbounded sequence consisting solely of Fibonacci numbers such that for any
--   four consecutive terms, the maximum is the sum of the two minimum terms.
--
--   Conjecture: The sequence shown in the entry has this property.
-- source:
--   https://oeis.org/A327035

import Mathlib
import Definitions.hex_33.hex_59.Def_Sublemma_Rem_oeis_A327035

set_option autoImplicit false

open Problem

namespace Sublemma.OEIS
theorem oeis_a327035 : ∀ n : ℕ, 0 ≤ a n := by sorry
end Sublemma.OEIS
