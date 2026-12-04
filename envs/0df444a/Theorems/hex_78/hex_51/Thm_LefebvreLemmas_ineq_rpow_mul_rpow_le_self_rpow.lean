-- Prove2me | Theorems.hex_78.hex_51.Thm_LefebvreLemmas_ineq_rpow_mul_rpow_le_self_rpow
-- name    : LefebvreLemmas.ineq_rpow_mul_rpow_le_self_rpow
-- status  : Proved
-- author  : @Secousses
-- created : 2026-12-04T07:35:08.781489+00:00
-- url     : https://prove2.me/theorems/7851f347-6354-5e46-bb22-b5b3e1e011ea
-- title:
--   Rpow self mul
-- statement:
--   For all reals $a, b > 0$,
--   $$a^{b}\, b^{a} \le a^{a}\, b^{b}.$$
--
--   **Attribution.** *Lefebvre's lemmas*, a series of short reusable lemmas formalised in Lean 4.
-- source:
--   Original; folklore (equivalent to (a-b)(log a - log b) >= 0).

import Mathlib
set_option autoImplicit false

namespace LefebvreLemmas

theorem ineq_rpow_mul_rpow_le_self_rpow (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : a ^ b * b ^ a ≤ a ^ a * b ^ b := by sorry

end LefebvreLemmas
