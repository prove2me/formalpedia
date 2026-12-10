-- Prove2me | Theorems.hex_8c.hex_7a.Thm_RamanujanLostNotebook_PartI_arithmetic_t2
-- name    : RamanujanLostNotebook.PartI.arithmetic_t2
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T08:37:12.095583+00:00
-- url     : https://prove2.me/theorems/8c7a4fe6-af09-4ac4-9880-49bd8cb38684
-- title:
--   Two-triangle divisor formula
-- statement:
--   For every n≥0, t₂(n) is the number of divisors of 4n+1 congruent to 1 modulo 4 minus those congruent to 3 modulo 4. Here r_k counts ordered signed integer k-tuples of squares and t_k counts ordered nonnegative triangular indices; their zero values are one.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 18, Section 18.2, arithmetic interpretation t2, p. 398, eq. (18.2.3).

import Mathlib
import Definitions.hex_07.hex_ac.Def_RamanujanLostNotebook_PartI_ch18_ch18TriangleCount

namespace RamanujanLostNotebook.PartI
theorem arithmetic_t2 (n : ℕ) :
    ch18TriangleCount 2 n =
      (∑ d ∈ Nat.divisors (4 * n + 1), if d % 4 = 1 then (1 : ℤ) else 0) -
      (∑ d ∈ Nat.divisors (4 * n + 1), if d % 4 = 3 then (1 : ℤ) else 0) := by sorry
end RamanujanLostNotebook.PartI
