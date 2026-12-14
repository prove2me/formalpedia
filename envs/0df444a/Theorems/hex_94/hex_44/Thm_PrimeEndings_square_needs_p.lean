-- Prove2me | Theorems.hex_94.hex_44.Thm_PrimeEndings_square_needs_p
-- name    : PrimeEndings.square_needs_p
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T06:05:14.975482+00:00
-- url     : https://prove2.me/theorems/944467ef-8d25-5da3-83b6-dc13a24c4b27
-- title:
--   The only prime dividing p squared is p
-- statement:
--   If $p$ and $q$ are primes and $q$ divides $p\cdot p$, then $q=p$. So if $p$ is left out of the sieve, $p^2$ is never crossed out.
-- source:
--   mfala22ss, A window form of the sieve of Eratosthenes on the residues prime to ten, with a machine-checked proof (2026), https://github.com/mfala22ss/prime-endings, Lean file lean/Solution.lean, `square_needs_p`

import Definitions.hex_5b.hex_45.Def_PrimeEndings_Defs
import Mathlib

open PrimeEndings

namespace PrimeEndings
theorem square_needs_p (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (h : q ∣ p * p) : q = p := by sorry
end PrimeEndings
