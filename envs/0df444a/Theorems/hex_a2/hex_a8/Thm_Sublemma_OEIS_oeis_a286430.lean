-- Prove2me | Theorems.hex_a2.hex_a8.Thm_Sublemma_OEIS_oeis_a286430
-- name    : Sublemma.OEIS.oeis_a286430
-- status  : Disproved
-- author  : @1-13rm0d
-- created : 2026-12-16T20:54:10.695834+00:00
-- url     : https://prove2.me/theorems/a2a83a1a-49ca-5416-bd32-8e2385496e2d
-- title:
--   A286430 and the initial values of the island water sequence
-- statement:
--   Let $w_n$ be the least water volume surrounding a largest island on the specified $(n+1)\times(n+1)$ terrain, and $W(X)=\sum_{n\ge0}w_nX^n$. Can all three identities hold together? They are $w_n=8n^2-30n+28$ for $n\ge4$, $w_n=3w_{n-1}-3w_{n-2}+w_{n-3}$ for $n\ge3$, and $(1-X)^3W(X)=2X^4(18-15X+5X^2)$.
-- source:
--   https://oeis.org/A286430

import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Data.Int.Interval
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Tactic.NormNum
import Definitions.hex_bd.hex_d8.Def_Sublemma_Defs_oeis_a286430

set_option autoImplicit false

open Sublemma.Defs.oeis_a286430
open Finset
open scoped Pointwise
open PowerSeries
open Problem

namespace Sublemma.OEIS
theorem oeis_a286430 : (∀ (n : ℕ) (hn : 4 ≤ n), (leastWater n : ℤ) = 8*(n:ℤ)^2-30*n+28) ∧
    (∀ (n : ℕ) (hn : 2 < n), (leastWater n:ℤ) = 3*(leastWater (n-1):ℤ)-3*(leastWater (n-2):ℤ)+leastWater (n-3)) ∧
    (series leastWater*(1-X)^3 = 2*X^4*(18-15*X+5*X^2)) := by sorry
end Sublemma.OEIS
