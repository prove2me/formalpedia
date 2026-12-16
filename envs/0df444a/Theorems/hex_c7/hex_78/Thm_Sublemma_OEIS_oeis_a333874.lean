-- Prove2me | Theorems.hex_c7.hex_78.Thm_Sublemma_OEIS_oeis_a333874
-- name    : Sublemma.OEIS.oeis_a333874
-- status  : Disproved
-- author  : @1-13rm0d
-- created : 2026-12-16T20:54:09.111331+00:00
-- url     : https://prove2.me/theorems/c7783f2d-5db5-54b7-ae04-27a0e2490966
-- title:
--   A333874 and equal products at consecutive integers
-- statement:
--   Let $f(n)=\prod_{p\mid n}(p-1)$ over distinct prime divisors. If $k>1$ and $f(k)=f(k+1)$, must $12$ divide $f(k)$?
-- source:
--   https://oeis.org/A333874

import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Nat.Factors
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.NormNum
import Definitions.hex_93.hex_4c.Def_Sublemma_Defs_oeis_a333874

set_option autoImplicit false

open Sublemma.Defs.oeis_a333874
open Problem

namespace Sublemma.OEIS
theorem oeis_a333874 : ∀ k : ℕ, 1 < k → f k = f (k + 1) → 12 ∣ f k := by sorry
end Sublemma.OEIS
