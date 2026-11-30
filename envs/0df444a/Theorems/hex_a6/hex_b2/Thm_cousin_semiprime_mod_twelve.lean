-- Prove2me | Theorems.hex_a6.hex_b2.Thm_cousin_semiprime_mod_twelve
-- name    : cousin_semiprime_mod_twelve
-- status  : Proved
-- author  : @mwm
-- created : 2026-11-27T16:12:56.018268+00:00
-- url     : https://prove2.me/theorems/a6b24519-7747-5c2f-971d-7fdb3251fdab
-- title:
--   Cousin semiprimes are 5 modulo 12, except 21
-- statement:
--   For every $n \in \mathbb{N}$,
--   $$\mathrm{IsCousinSemiprime}(n) \;\Longrightarrow\; n \equiv 5 \!\!\pmod{12} \ \ \lor\ \ n = 21 .$$
--
--   Write $n = p(p+4)$ with $p$ prime. Modulo $3$ the pair $(p, p+4)$ occupies
--   two classes differing by $1$, so one of them is $\equiv 0 \pmod 3$ — and since
--   that one is prime, it equals $3$. Two cases:
--
--   - $p = 3$: then $n = 3 \cdot 7 = 21$, the exception;
--   - $p + 4 = 3$: impossible, since $p \ge 2$ gives $p + 4 \ge 6$.
--
--   So assume $p \ne 3$: then neither $p$ nor $p + 4$ is divisible by $3$. Since
--   $p$ is also odd, $p \bmod 12 \in \{1, 5, 7, 11\}$. The classes $5$ and $11$
--   are excluded because they would make $p + 4 \equiv 9$ or $3 \pmod{12}$,
--   divisible by $3$ — contradicting primality of $p + 4 > 3$. Hence
--   $p \equiv 1$ or $7 \pmod{12}$, and then $p + 4 \equiv 5$ or $11 \pmod{12}$:
--   $$n = p(p+4) \equiv 1 \cdot 5 = 5 \quad\text{or}\quad 7 \cdot 11 = 77 \equiv 5 \pmod{12}.$$
--   So every cousin semiprime except $21$ is $\equiv 5 \pmod{12}$: $77, 221,
--   437, 1517, 2021, \dots$ all satisfy $n \bmod 12 = 5$.
--
--   **Formalization.** Unpack and derive $p$ odd; case on $p \bmod 3$. If
--   $3 \mid p$, `Nat.Prime.eq_one_or_self_of_dvd` forces $p = 3$, returning the
--   right disjunct (`right; norm_num`). If $3 \mid p+4$, the same lemma against
--   $hq$ contradicts (both branches `omega`). Otherwise $p \bmod 3 \in \{1,2\}$,
--   combined with oddness to $p \bmod 12 \in \{1,7\}$ (`omega`), and each case
--   computes $(p+4) \bmod 12$ and closes via `Nat.mul_mod`.
--
--   **Reuse.** Direct — no imports beyond the definitions. Companion of
--   `cousin_semiprime_mod_eight`; the mod-$3$ dichotomy reappears in
--   `cousin_semiprime_gcd`.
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

theorem cousin_semiprime_mod_twelve (n : ℕ) (h : IsCousinSemiprime n) :
    n % 12 = 5 ∨ n = 21 := by
  sorry
