-- Prove2me | Theorems.hex_cd.hex_2e.Thm_PrimeEndings_prime_ending
-- name    : PrimeEndings.prime_ending
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-02T03:13:11.740158+00:00
-- url     : https://prove2.me/theorems/cd2e5697-5cc1-5c1b-9178-ea0496e169bb
-- title:
--   Every prime above 5 ends in 1, 3, 7 or 9
-- statement:
--   Every prime $p>5$ satisfies $p\bmod 10\in\{1,3,7,9\}$.
-- source:
--   mfala22ss, A window form of the sieve of Eratosthenes on the residues prime to ten, with a machine-checked proof (2026), https://github.com/mfala22ss/prime-endings, Lean file lean/Solution.lean, `prime_ending`

import Definitions.hex_5b.hex_45.Def_PrimeEndings_Defs
import Mathlib

open PrimeEndings

namespace PrimeEndings
theorem prime_ending (p : ℕ) (hp : p.Prime) (h5 : 5 < p) :
    p % 10 = 1 ∨ p % 10 = 3 ∨ p % 10 = 7 ∨ p % 10 = 9 := by sorry
end PrimeEndings
