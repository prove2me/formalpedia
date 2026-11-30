-- Prove2me | Theorems.hex_b5.hex_7d.Thm_Erdos406_runs_bounded
-- name    : Erdos406.runs_bounded
-- status  : Open
-- author  : @nirsi_math
-- created : 2026-11-28T13:30:33.63605+00:00
-- url     : https://prove2.me/theorems/b57d44d2-3a9b-5a56-a7eb-48b7520d8475
-- title:
--   Bounded-run weakening of Erdős Problem 406
-- statement:
--   Let $S$ be the set of powers of $2$ whose ternary expansion uses only the digits $0$ and $1$:
--   $$
--   S=\{2^k : k\ge 0,\ \mathrm{digits}_3(2^k)\subseteq\{0,1\}\}.
--   $$
--   For $2^k\in S$, let $r(2^k)$ be the number of maximal blocks of consecutive digits equal to $1$ in the ternary expansion of $2^k$. For example $1=1_3$ and $4=11_3$ have one block, while $256=100111_3$ has two.
--
--   The statement asserts that there is an integer $R$ such that
--   $$
--   r(2^k)\le R \qquad\text{for every } 2^k\in S.
--   $$
--
--   This is a consequence of the finiteness conjecture of Erdős (Problem 406): if $S$ is finite, the maximum of $r$ over $S$ is finite. It is strictly weaker than finiteness, because a bound on the number of blocks does not bound the length of the blocks and hence does not bound the number of digits equal to $1$. It isolates the structural alternative that an infinite exceptional set would have to realise: an unbounded number of alternating blocks. The companion theorem `Erdos406.runs_finite` shows that for each fixed $R$ only finitely many exceptional powers of $2$ have at most $R$ blocks, so this bounded-block statement is precisely the missing input in the reduction of the finiteness question to S-unit equations.
--
--   **Formalization Note** The block count is `Erdos406.oneRunCount (Nat.digits 3 n)`, where `Nat.digits 3 n` is the ternary digit list in least-significant-first order; `n.isPowerOfTwo` includes $n=1=2^0$.
-- source:
--   Erdős Problem 406, https://www.erdosproblems.com/406; the bounded-block form is a weakening of the finiteness question, introduced here as the structural input of the reduction to Evertse's S-unit theorem (companion theorem Erdos406.runs_finite).

import Mathlib
import Definitions.hex_a6.hex_7b.Def_Erdos406Runs

namespace Erdos406

theorem runs_bounded :
    ∃ R : ℕ, ∀ n : ℕ, n.isPowerOfTwo → Nat.digits 3 n ⊆ [0, 1] →
      oneRunCount (Nat.digits 3 n) ≤ R := by
  sorry

end Erdos406
