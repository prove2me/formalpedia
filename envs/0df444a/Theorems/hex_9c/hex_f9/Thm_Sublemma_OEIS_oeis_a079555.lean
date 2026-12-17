-- Prove2me | Theorems.hex_9c.hex_f9.Thm_Sublemma_OEIS_oeis_a079555
-- name    : Sublemma.OEIS.oeis_a079555
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-17T01:23:30.991663+00:00
-- url     : https://prove2.me/theorems/9cf920ab-4a53-5a9f-abce-04a95f5684f3
-- title:
--   Sublemma.OEIS.oeis_a079555
-- statement:
--   Sublemma.OEIS.oeis_a079555
-- source:
--   https://oeis.org/A079555

import Mathlib

set_option autoImplicit false

namespace Sublemma.OEIS
theorem oeis_a079555 :
    Filter.Tendsto
      (fun N : ℕ => ∏ k ∈ Finset.Icc 1 N, (1 + (1 / 2 : ℝ) ^ k))
      Filter.atTop
      (nhds (2 + ∑' k : ℕ, (1 : ℝ) / ∏ i ∈ Finset.Icc 2 (k + 2), ((2 : ℝ) ^ i - 1))) := by sorry
end Sublemma.OEIS
