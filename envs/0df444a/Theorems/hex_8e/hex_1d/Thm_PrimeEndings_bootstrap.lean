-- Prove2me | Theorems.hex_8e.hex_1d.Thm_PrimeEndings_bootstrap
-- name    : PrimeEndings.bootstrap
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-02T03:16:22.287005+00:00
-- url     : https://prove2.me/theorems/8e1d13d3-b264-5cb9-b359-d4acce7a195c
-- title:
--   Primes up to Y decide everything up to Y squared
-- statement:
--   If $n\le Y^2$ then $n$ is prime iff $n>1$ and every prime $p\le Y$ dividing $n$ equals $n$.
-- source:
--   mfala22ss, A window form of the sieve of Eratosthenes on the residues prime to ten, with a machine-checked proof (2026), https://github.com/mfala22ss/prime-endings, Lean file lean/Solution.lean, `bootstrap`

import Definitions.hex_5b.hex_45.Def_PrimeEndings_Defs
import Mathlib

open PrimeEndings

namespace PrimeEndings
theorem bootstrap (Y n : ℕ) (hn : n ≤ Y * Y) :
    n.Prime ↔ (1 < n ∧ ∀ p, p.Prime → p ≤ Y → p ∣ n → p = n) := by sorry
end PrimeEndings
