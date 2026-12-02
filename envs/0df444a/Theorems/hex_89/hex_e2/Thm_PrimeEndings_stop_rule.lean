-- Prove2me | Theorems.hex_89.hex_e2.Thm_PrimeEndings_stop_rule
-- name    : PrimeEndings.stop_rule
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-02T03:16:56.814885+00:00
-- url     : https://prove2.me/theorems/89e22f04-3767-5031-b330-6501c4b9f85a
-- title:
--   Stop rule of the pick-up loop
-- statement:
--   If $3\le P<p$, nothing between $P$ and $p$ is still standing, $x<p^2$ and $m\le x$ is still standing, then $m$ is prime.
-- source:
--   mfala22ss, A window form of the sieve of Eratosthenes on the residues prime to ten, with a machine-checked proof (2026), https://github.com/mfala22ss/prime-endings, Lean file lean/Solution.lean, `stop_rule`

import Definitions.hex_5b.hex_45.Def_PrimeEndings_Defs
import Mathlib

open PrimeEndings

namespace PrimeEndings
theorem stop_rule (P p x m : ℕ) (hP : 3 ≤ P) (hPp : P < p)
    (hmin : ∀ m, P < m → m < p → ¬ Alive P m) (hx : x < p * p) (hm : m ≤ x)
    (ha : Alive P m) : m.Prime := by sorry
end PrimeEndings
