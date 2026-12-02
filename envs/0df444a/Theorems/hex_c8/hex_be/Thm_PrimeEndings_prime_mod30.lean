-- Prove2me | Theorems.hex_c8.hex_be.Thm_PrimeEndings_prime_mod30
-- name    : PrimeEndings.prime_mod30
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-02T03:13:34.184302+00:00
-- url     : https://prove2.me/theorems/c8bef46e-d66a-59a0-9f68-95d6abbe9e15
-- title:
--   The mod-30 wheel loses no prime
-- statement:
--   Every prime $p>5$ satisfies $p\bmod 30\in\{1,7,11,13,17,19,23,29\}$.
-- source:
--   mfala22ss, A window form of the sieve of Eratosthenes on the residues prime to ten, with a machine-checked proof (2026), https://github.com/mfala22ss/prime-endings, Lean file lean/Solution.lean, `prime_mod30`

import Definitions.hex_5b.hex_45.Def_PrimeEndings_Defs
import Mathlib

open PrimeEndings

namespace PrimeEndings
theorem prime_mod30 (p : ℕ) (hp : p.Prime) (h5 : 5 < p) :
    p % 30 = 1 ∨ p % 30 = 7 ∨ p % 30 = 11 ∨ p % 30 = 13 ∨
      p % 30 = 17 ∨ p % 30 = 19 ∨ p % 30 = 23 ∨ p % 30 = 29 := by sorry
end PrimeEndings
