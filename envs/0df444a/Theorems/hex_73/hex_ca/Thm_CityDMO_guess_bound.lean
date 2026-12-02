-- Prove2me | Theorems.hex_73.hex_ca.Thm_CityDMO_guess_bound
-- name    : CityDMO.guess_bound
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-01T12:16:41.102814+00:00
-- url     : https://prove2.me/theorems/73ca17fb-9188-566f-8268-96dcfc91d2c7
-- title:
--   Guessing a second database bit from a PIR answer
-- statement:
--   Let $P$ be a perfectly correct PIR for $n$-bit databases with $\ell$-bit answers. Let $g$ be any function that, given an ordered pair $(i,j)$ of distinct indices, client coins $r$ and an answer $a\in\{0,1\}^\ell$, outputs a bit. Then
--   $$\Pr\big[g((i,j),r,\mathrm{answer}(x,\mathrm{query}(i,r),s))=x_j\big]\le 1-\delta(n,\ell),$$
--   where $(i,j)$ is a uniform pair of distinct indices, and $r$, $x\in\{0,1\}^n$ and $s$ are uniform and independent.
-- source:
--   G. Di Crescenzo, T. Malkin, R. Ostrovsky, Single Database Private Information Retrieval Implies Oblivious Transfer, EUROCRYPT 2000, LNCS 1807, https://doi.org/10.1007/3-540-45539-6_10 (main theorem: non-trivial single-server PIR implies honest-but-curious 1-out-of-2 OT, via parallel runs and XOR). The explicit bound delta(n,l) and the fixed hybrid reduction are this formalization's quantitative form.

import Definitions.hex_7c.hex_d6.Def_CityDMO

namespace CityDMO

/-- **Core guessing bound.** In a perfectly correct PIR with `ℓ`-bit answers, a receiver that
queried index `i` and then tries to guess the bit `x_j` at another random index `j ≠ i`,
from its coins and the answer, succeeds with probability at most `1 - δ(n, ℓ)` over a
uniform database `x`, uniform distinct pair `(i, j)`, and uniform coins. The guesser `g`
is arbitrary (computationally unbounded). -/
theorem guess_bound {n ℓ : ℕ} (P : PIR n ℓ) (hP : P.Correct) (g : Pair n → P.R → Bits ℓ → Bool) :
    prob (fun u : RCoin P × SCoin P => g u.1.1 u.1.2 (ans P u.1 u.2) = u.2.1 u.1.1.1.2) ≤
      1 - δ n ℓ := by sorry

end CityDMO
