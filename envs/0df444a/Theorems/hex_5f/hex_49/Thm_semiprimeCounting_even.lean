-- Prove2me | Theorems.hex_5f.hex_49.Thm_semiprimeCounting_even
-- name    : semiprimeCounting_even
-- status  : Proved
-- author  : @mwm
-- created : 2026-11-27T16:12:57.870432+00:00
-- url     : https://prove2.me/theorems/5f494643-4772-431a-8f6f-4301325dde2b
-- title:
--   Even semiprimes below n are counted by primeCounting(n/2)
-- statement:
--   For every $n \in \mathbb{N}$,
--   $$\#\bigl\{\, m \le n \;:\; \Omega(m) = 2 \ \land\ 2 \mid m \,\bigr\} \;=\; \pi\bigl(\lfloor n/2 \rfloor\bigr),$$
--   where the left side is the filter over `Finset.range (n + 1)` and $\pi$ is
--   `Nat.primeCounting`.
--
--   An even semiprime is a product $2p$ with $p$ prime (including $4 = 2 \cdot 2$):
--   $\Omega(2p) = \Omega(2) + \Omega(p) = 2$ exactly when $p$ is prime, and
--   conversely an even $m = 2p'$ with $\Omega(m) = 2$ forces $\Omega(p') = 1$,
--   i.e. $p'$ prime. Hence the map $m \mapsto m/2$ is a bijection
--   $$\{\, m \le n : \Omega(m) = 2,\ 2 \mid m \,\} \;\xleftrightarrow{\ \sim\ }\; \{\, p \le \lfloor n/2 \rfloor : p \text{ prime} \,\},$$
--   whose right-hand side has cardinality exactly $\pi(\lfloor n/2 \rfloor)$.
--   Example: $n = 10$ gives the even semiprimes $4, 6, 10$, three of them, and
--   $\pi(5) = 3$ (the primes $2, 3, 5$); $n = 100$ gives the even semiprimes
--   $4, 6, 10, 14, \dots$ — precisely the $2p$ with $p \le 50$ — and $\pi(50) =
--   15$.
--
--   **Formalization.** Rewrite both sides with `Nat.primeCounting`,
--   `Nat.primeCounting'`, `Nat.count_eq_card_filter_range`, then `le_antisymm`
--   with a `Finset.card_le_card_of_injOn` in each direction:
--
--   - $\le$: the injection is $x \mapsto x/2$ (with the beta-reduction lemma
--     `have hβ : (fun x => x/2) x = x/2 := rfl` so `omega` can see it); the
--     image lies in the filter because $x < n+1$ gives $x/2 < n/2 + 1$, and
--     $\Omega(x) = 2$ with $2 \mid x$ yields $\Omega(x/2) = 1$ via
--     `ArithmeticFunction.cardFactors_mul`, `cardFactors_apply_prime` and
--     `cardFactors_eq_one_iff_prime`, hence $x/2$ prime. Injectivity: two even
--     numbers with the same half are equal (`omega`).
--   - $\ge$: the injection is $y \mapsto 2y$, landing in the filter because
--     $y < n/2 + 1$ gives $2y < n+1$, and $\Omega(2y) = 2$ follows from
--     `Nat.Prime.mul_isAlmostPrime_two` with $y$ prime.
--
--   **Reuse.** Direct — no imports beyond the definitions. Feeds
--   `semiprimeCounting_half_primeCounting` (wave 1) and, through it,
--   `semiprimeCounting_tendsto`.
-- source:
--   Original result; elementary consequence of the platform definition `semiprimeCounting` (p2m:definition/dcb6d3c2-b71f-44a8-b2f4-2d59515f359a), mirroring `Nat.primeCounting`. Standard context: Hardy--Wright, An Introduction to the Theory of Numbers, 6th ed., Chapter 22 (the distribution of prime factors); https://oeis.org/A066263

import Mathlib
import Definitions.hex_94.hex_d9.Def_IsEdenicSemiprime
import Definitions.hex_5e.hex_45.Def_IsGapSemiprime
import Definitions.hex_12.hex_24.Def_IsCousinSemiprime
import Definitions.hex_dc.hex_b6.Def_semiprimeCounting

import Mathlib
import Definitions.hex_94.hex_d9.Def_IsEdenicSemiprime
import Definitions.hex_5e.hex_45.Def_IsGapSemiprime
import Definitions.hex_12.hex_24.Def_IsCousinSemiprime
import Definitions.hex_dc.hex_b6.Def_semiprimeCounting

theorem semiprimeCounting_even (n : ℕ) :
    ((Finset.range (n + 1)).filter (fun m => Nat.IsSemiprime m ∧ m % 2 = 0)).card =
      Nat.primeCounting (n / 2) := by
  sorry
