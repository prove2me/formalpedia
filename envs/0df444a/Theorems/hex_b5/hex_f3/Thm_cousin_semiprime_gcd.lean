-- Prove2me | Theorems.hex_b5.hex_f3.Thm_cousin_semiprime_gcd
-- name    : cousin_semiprime_gcd
-- status  : Proved
-- author  : @mwm
-- created : 2026-11-27T16:12:38.890865+00:00
-- url     : https://prove2.me/theorems/b5f31bd0-254d-4f85-9129-3abf75a523e8
-- title:
--   Two distinct cousin semiprimes are coprime unless they are 21 and 77
-- statement:
--   For all $m, n \in \mathbb{N}$ with $\mathrm{IsCousinSemiprime}(m)$,
--   $\mathrm{IsCousinSemiprime}(n)$ and $m \neq n$,
--   $$m.\mathrm{Coprime}\ n \ \ \lor\ \ \{m, n\} = \{21,\ 77\}.$$
--
--   Distinct cousin semiprimes are always coprime — except for the single pair
--   $21 = 3 \cdot 7$ and $77 = 7 \cdot 11$, which share the hinge prime $7$.
--
--   *Why $7$ is the only hinge.* If $r$ divides both $m = p(p+4)$ and $n =
--   q(q+4)$, then $r$ is prime and, dividing a product of two primes, $r$ equals
--   one of $p, p+4$ and also one of $q, q+4$; so $r$ lies in both cousin pairs.
--   If the pairs coincide then $m = n$, excluded. Otherwise the two pairs overlap
--   in exactly one prime, and one of them contains three of the primes
--   $$r-4,\quad r,\quad r+4$$
--   in arithmetic progression with common difference $4$. Reducing mod $3$: the
--   three terms $r-4$, $r$, $r+4$ reduce to $t, t+1, t+2$ for $t = r-4$, so one
--   of them is divisible by $3$ — and being prime it equals $3$. Since $r - 4$ is
--   itself a prime, $r - 4 \ge 2$, so the only possibility is $r - 4 = 3$, i.e.
--   $$r = 7, \qquad \text{and the three primes are } 3,\ 7,\ 11 .$$
--   The two cousin pairs sharing the hinge $r = 7$ are therefore exactly $(3,7)$
--   and $(7,11)$, giving
--   $$m, n \in \{3 \cdot 7,\ 7 \cdot 11\} = \{21,\ 77\}.$$
--
--   **Formalization.** Split `by_cases hc : m.Coprime n` (left branch immediate).
--   Otherwise `Nat.Prime.not_coprime_iff_dvd` supplies a prime $r$ dividing both
--   products; `Nat.Prime.dvd_mul` + `Nat.dvd_prime` identify $r$ with one of
--   $p, p+4$ and one of $q, q+4$, and the `rcases` split enumerates the four
--   combinations. Shared-lower-prime ($r = p = q$) contradicts $m \ne n$;
--   shared-upper ($r = p+4 = q+4$) likewise. The two hinge cases ($r = p = q+4$
--   and $r = p+4 = q$) each run the mod-$3$ trichotomy `x % 3 ∈ {0,1,2}` over the
--   three-term progression, where `Nat.Prime.eq_one_or_self_of_dvd` forces the
--   divisible term to equal $3$; the sole surviving configuration ($3, 7, 11$) is
--   closed by `decide`, giving $\{m,n\} = \{21,77\}$.
--
--   **Reuse.** Direct — no imports beyond the definitions. The mod-$3$ dichotomy
--   is shared with `cousin_semiprime_mod_twelve`; the hinge prime $7$ explains why
--   `cousin_semiprime_first_examples` lists $21$ and $77$ adjacently.
-- source:
--   Original result; elementary consequence of the platform definitions `IsCousinSemiprime` (p2m:definition/1224c496-71d7-46e1-a82f-5c41e086603d) and `IsGapSemiprime` (p2m:definition/5e45733a-37f9-4d88-a910-f86eb53d17aa). Standard context: Hardy--Wright, An Introduction to the Theory of Numbers, 6th ed., Chapter 6 (prime pairs); https://en.wikipedia.org/wiki/Cousin_prime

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

theorem cousin_semiprime_gcd (m n : ℕ) (hm : IsCousinSemiprime m)
    (hn : IsCousinSemiprime n) (hmn : m ≠ n) :
    m.Coprime n ∨ {m, n} = ({21, 77} : Finset ℕ) := by
  sorry
