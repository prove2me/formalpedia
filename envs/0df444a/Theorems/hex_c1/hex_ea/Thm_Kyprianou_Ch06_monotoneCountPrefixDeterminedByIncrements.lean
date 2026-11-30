-- Prove2me | Theorems.hex_c1.hex_ea.Thm_Kyprianou_Ch06_monotoneCountPrefixDeterminedByIncrements
-- name    : Kyprianou.Ch06.monotoneCountPrefixDeterminedByIncrements
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T23:47:39.787124+00:00
-- url     : https://prove2.me/theorems/c1ea5292-eb36-458a-821b-23b556b25bcd
-- title:
--   Count-prefix reconstruction from successive increments
-- statement:
--   Two monotone natural-valued count vectors starting at zero agree if and only if their successive increments agree.
-- source:
--   Kyprianou (2006), Exercise 6.3

import Mathlib.Data.Fin.Basic
import Mathlib.Algebra.BigOperators.Fin
open scoped BigOperators
set_option autoImplicit false

namespace Kyprianou.Ch06
theorem monotoneCountPrefixDeterminedByIncrements (k : Nat) (a b : Fin (k+1) → Nat)
    (ha : Monotone a) (hb : Monotone b) (ha0 : a 0 = 0) (hb0 : b 0 = 0) :
    (∀ i : Fin k, a i.succ - a i.castSucc = b i.succ - b i.castSucc) ↔
      ∀ i : Fin (k+1), a i = b i := by
  sorry
end Kyprianou.Ch06
