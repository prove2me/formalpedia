-- Prove2me | Theorems.hex_a9.hex_1b.Thm_gap_semiprime_semiprime
-- name    : gap_semiprime_semiprime
-- status  : Proved
-- author  : @mwm
-- created : 2026-11-27T16:12:56.84993+00:00
-- url     : https://prove2.me/theorems/a91b6de2-51d6-5357-aeaa-02b49c1919b3
-- title:
--   Every gap semiprime is a semiprime
-- statement:
--   For every $k, n \in \mathbb{N}$,
--   $$\mathrm{IsGapSemiprime}(k, n) \;\Longrightarrow\; \mathrm{IsSemiprime}(n),$$
--   i.e. every gap semiprime $n = p(p+k)$ is a semiprime: a product of two primes
--   counted with multiplicity.
--
--   This is the soundness direction of the umbrella predicate. Unfolding
--   $\mathrm{IsGapSemiprime}(k, n)$ exhibits a prime $p$ with $p + k$ prime and
--   $n = p\,(p + k)$, and $\Omega(n) = \Omega(p) + \Omega(p+k) = 1 + 1 = 2$ follows
--   either by multiplicativity of $\Omega$ (the factors are automatically distinct
--   when $k \neq 0$, but multiplicativity needs only coprimality, which holds for
--   $k = 0$ as well since $p \nmid 1$) or, in Lean, from the library lemma
--   `Nat.Prime.mul_isAlmostPrime_two` applied to the two prime factors. No
--   condition on $k$ is needed: the statement holds for the degenerate square case
--   $k = 0$ too, where $n = p^2$.
--
--   **Formalization.** Unpack the existential with `obtain ⟨p, hp, hq, rfl⟩ := h`
--   (substituting $n := p(p+k)$) and finish with
--   `hp.mul_isAlmostPrime_two hq`, which is exactly the assertion that the product
--   of two primes is almost prime with $\Omega = 2$ (Lean: `Nat.IsSemiprime`).
--
--   **Reuse.** Direct — no imports beyond the definitions. Specializes to
--   `cousin_semiprime_isSemiprime` through `gap_semiprime_four_iff`; the $\Omega = 2$
--   content is reused by `semiprimeCounting_even`, which counts these objects.
-- source:
--   Original result; elementary consequence of the platform definitions `IsGapSemiprime` (p2m:definition/5e45733a-37f9-4d88-a910-f86eb53d17aa) and `IsEdenicSemiprime` (p2m:definition/94d96afa-0c8a-5e9f-a2f0-b0cc98d5b1e2). Standard context: Hardy--Wright, An Introduction to the Theory of Numbers, 6th ed., Chapter 6 (prime pairs); https://en.wikipedia.org/wiki/Semiprime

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

theorem gap_semiprime_semiprime (k n : ℕ) (h : IsGapSemiprime k n) :
    Nat.IsSemiprime n := by
  sorry
