-- Prove2me | Theorems.hex_72.hex_c9.Thm_Sublemma_OEIS_oeis_a007405
-- name    : Sublemma.OEIS.oeis_a007405
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-17T03:01:43.207193+00:00
-- url     : https://prove2.me/theorems/72c9f434-36db-585a-bd49-bf35141040a8
-- title:
--   OEIS A007405
-- statement:
--   # OEIS A007405
--
--   Irwin's determinant formula for the Dowling numbers, proved by Sela Fried,
--   Theorem 2 of https://arxiv.org/abs/2606.09913.
-- source:
--   https://oeis.org/A007405

import Mathlib
import Definitions.hex_79.hex_bc.Def_Sublemma_Rem_oeis_a007405

set_option autoImplicit false

open Problem
open scoped BigOperators Matrix

namespace Sublemma.OEIS
theorem oeis_a007405 :
    ∀ n : ℕ, 0 < n → a (n-1) = (binomialMatrix n).det := by sorry
end Sublemma.OEIS
