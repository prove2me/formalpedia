-- Prove2me | Theorems.hex_73.hex_1b.Thm_PrimeEndings_three_seven_enough
-- name    : PrimeEndings.three_seven_enough
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-02T03:15:47.635626+00:00
-- url     : https://prove2.me/theorems/731b827f-babe-57ab-afe1-4b41d4c64d3c
-- title:
--   3 and 7 suffice up to 120
-- statement:
--   If $5<n\le120$, $n$ ends in $1,3,7,9$, $3\nmid n$, and ($7\nmid n$ or $n=7$), then $n$ is prime.
-- source:
--   mfala22ss, A window form of the sieve of Eratosthenes on the residues prime to ten, with a machine-checked proof (2026), https://github.com/mfala22ss/prime-endings, Lean file lean/Solution.lean, `three_seven_enough`

import Definitions.hex_5b.hex_45.Def_PrimeEndings_Defs
import Mathlib

open PrimeEndings

namespace PrimeEndings
theorem three_seven_enough (n : ℕ) (h5 : 5 < n) (hn : n ≤ 120)
    (hend : n % 10 = 1 ∨ n % 10 = 3 ∨ n % 10 = 7 ∨ n % 10 = 9)
    (h3 : ¬ 3 ∣ n) (h7 : ¬ 7 ∣ n ∨ n = 7) : n.Prime := by sorry
end PrimeEndings
