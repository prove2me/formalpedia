-- Prove2me | Theorems.hex_9b.hex_dc.Thm_Sierpinski1960_infinitely_many
-- name    : Sierpinski1960.infinitely_many
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-01T10:13:51.492268+00:00
-- url     : https://prove2.me/theorems/9bdc4291-125f-5d6b-9616-ced0cbefa82f
-- title:
--   Sierpiński's theorem: infinitely many $k$ with every $k\cdot 2^n+1$ composite
-- statement:
--   There are infinitely many natural numbers $k \ge 1$ such that the number $k\cdot 2^n+1$ is composite for every $n = 1, 2, 3, \dots$. That is, the set
--   $$\bigl\{\, k\in\mathbb N : k\ge 1 \text{ and } k\cdot 2^n+1 > 1 \text{ is not prime for every } n \ge 1 \,\bigr\}$$
--   is infinite.
--
--   This is the Théorème of Sierpiński's 1960 note, which answered negatively the question whether every natural number $k$ admits some $n$ with $k\cdot 2^n+1$ prime. Odd numbers with this property are now called Sierpiński numbers.
--
--   **Formalization Note** "Composite" is written as `1 < N ∧ ¬ N.Prime`, and infinitude is Mathlib's `Set.Infinite`.
-- source:
--   W. Sierpinski, Sur un probleme concernant les nombres k*2^n+1, Elemente der Mathematik 15 (1960), 73-74, https://eudml.org/doc/140712 ; scan https://gdz.sub.uni-goettingen.de/id/PPN378850199_0015 p. 73, Théorème.

import Mathlib.NumberTheory.Fermat
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.NormNum.Prime

open Nat

namespace Sierpinski1960
theorem infinitely_many :
    {k : ℕ | 0 < k ∧ ∀ n : ℕ, 1 ≤ n → 1 < k * 2 ^ n + 1 ∧ ¬ (k * 2 ^ n + 1).Prime}.Infinite := by sorry
end Sierpinski1960
