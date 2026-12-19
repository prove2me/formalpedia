-- Prove2me | Theorems.hex_bc.hex_ac.Thm_PrimeGaps_main_bounds
-- name    : PrimeGaps.main_bounds
-- status  : Proved
-- author  : @adnan.ahmad
-- created : 2026-12-19T00:46:18.373413+00:00
-- url     : https://prove2.me/theorems/bcac449b-4ea6-53e6-b1c2-e151e12c091f
-- title:
--   Difference-set intersection and lower Banach density of the preceding-gap set
-- statement:
--   Let $P_-$ consist of positive gaps $d$ for which every $M\in\mathbf N$ admits consecutive primes $a<b<c$ with $b-a>M$ and $c-b=d$. Write $L(k)$ for the common-leading-coefficient sieve assertion: for any $k$ distinct integral affine forms $Qt+b+h$, $Q>0$, with no fixed prime divisor, at least two are prime for arbitrarily large integral $t$. A finite integer set is admissible if it misses a residue class for every prime modulus. Let $(q,r)$ be one of $(1,295),(2,148),(6,99)$. For a set $T$ of positive integers, let $T_q=\{m:qm\in T\}$. A set is $\Delta_r^*$ if it contains a positive difference of every $r$-element integer set. Assume $L(50)$. With $T=P_-$, the set $T_q$ is $\Delta_r^*$, contains at least $\lfloor N/(r-1)\rfloor$ elements in $[1,N]$, and has lower Banach density at least $1/(r-1)$. The density is the limit inferior of the infimum of interval proportions over nonnegative starting points.
-- source:
--   https://hexagonmath.org/pdf/2612.03963v1#page=1 — Adnan Ahmad, Theorem 2

import Definitions.hex_22.hex_4a.Def_AhmadPrecedingGapBasics
set_option autoImplicit false

theorem PrimeGaps.main_bounds : PrimeGaps.DHL 50 →
  ∀ {q r : ℕ},
    PrimeGaps.Threshold q r →
      PrimeGaps.DeltaStar r (PrimeGaps.scaled PrimeGaps.PreGap q) ∧
        (∀ (N : ℕ), N / (r - 1) ≤ (PrimeGaps.window (PrimeGaps.scaled PrimeGaps.PreGap q) 0 N).card) ∧
          1 / ↑(r - 1) ≤ PrimeGaps.lowerBanach (PrimeGaps.scaled PrimeGaps.PreGap q) := by sorry
