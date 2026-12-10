-- Prove2me | Theorems.hex_74.hex_50.Thm_RamanujanLostNotebook_PartI_corollary_18_2_1
-- name    : RamanujanLostNotebook.PartI.corollary_18_2_1
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T08:38:03.131325+00:00
-- url     : https://prove2.me/theorems/745053e6-9e20-4175-97c8-d7fe9e0d520c
-- title:
--   Six-triangle divisor-square formula
-- statement:
--   For every integer n≥0, let t₆(n) count ordered six-tuples of nonnegative triangular indices summing to n, with t₆(0)=1. Then t₆(n)=(1/8)∑_{d|(4n+3),d≡3 mod 4}d²-(1/8)∑_{d|(4n+3),d≡1 mod 4}d².
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 18, Corollary 18.2.1, p. 400.

import Mathlib
import Definitions.hex_07.hex_ac.Def_RamanujanLostNotebook_PartI_ch18_ch18TriangleCount

namespace RamanujanLostNotebook.PartI
theorem corollary_18_2_1 (n : ℕ) :
    (ch18TriangleCount 6 n : ℚ) =
      (1 / 8 : ℚ) * (∑ d ∈ Nat.divisors (4 * n + 3),
        if d % 4 = 3 then (d : ℚ) ^ 2 else 0) -
      (1 / 8 : ℚ) * (∑ d ∈ Nat.divisors (4 * n + 3),
        if d % 4 = 1 then (d : ℚ) ^ 2 else 0) := by sorry
end RamanujanLostNotebook.PartI
