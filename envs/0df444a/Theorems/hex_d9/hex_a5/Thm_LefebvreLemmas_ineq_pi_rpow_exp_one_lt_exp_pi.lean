-- Prove2me | Theorems.hex_d9.hex_a5.Thm_LefebvreLemmas_ineq_pi_rpow_exp_one_lt_exp_pi
-- name    : LefebvreLemmas.ineq_pi_rpow_exp_one_lt_exp_pi
-- status  : Proved
-- author  : @Secousses
-- created : 2026-12-04T07:35:06.861323+00:00
-- url     : https://prove2.me/theorems/d9a57e25-92d8-5166-8f6f-62eaf86b3cfa
-- title:
--   Pi pow e lt
-- statement:
--   $$\pi^{e} < e^{\pi}.$$
--
--   **Attribution.** *Lefebvre's lemmas*, a series of short reusable lemmas formalised in Lean 4.
-- source:
--   Classical; folklore.

import Mathlib
set_option autoImplicit false

namespace LefebvreLemmas

theorem ineq_pi_rpow_exp_one_lt_exp_pi : Real.pi ^ Real.exp 1 < Real.exp Real.pi := by sorry

end LefebvreLemmas
