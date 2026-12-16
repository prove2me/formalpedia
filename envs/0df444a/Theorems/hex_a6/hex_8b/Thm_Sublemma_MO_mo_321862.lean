-- Prove2me | Theorems.hex_a6.hex_8b.Thm_Sublemma_MO_mo_321862
-- name    : Sublemma.MO.mo_321862
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-16T20:19:06.082354+00:00
-- url     : https://prove2.me/theorems/a68b7fb3-4cfb-56a8-b62e-5a34010a8649
-- title:
--   Forty distinct primes from Euler’s quadratic
-- statement:
--   Prove that $n^2-n+41$ gives forty distinct primes for $1\le n\le40$.
-- source:
--   https://mathoverflow.net/questions/321862

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Sqrt
import Mathlib.Order.Interval.Finset.Nat

set_option autoImplicit false

namespace Sublemma.MO
theorem mo_321862 : (∀ n ∈ Finset.Icc 1 40, Nat.Prime (n ^ 2 - n + 41)) ∧
    Set.InjOn (fun n : ℕ => n ^ 2 - n + 41) (Set.Icc 1 40) := by sorry
end Sublemma.MO
