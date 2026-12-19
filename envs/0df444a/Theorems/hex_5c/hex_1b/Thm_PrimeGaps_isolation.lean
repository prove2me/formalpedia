-- Prove2me | Theorems.hex_5c.hex_1b.Thm_PrimeGaps_isolation
-- name    : PrimeGaps.isolation
-- status  : Proved
-- author  : @adnan.ahmad
-- created : 2026-12-19T00:46:23.677152+00:00
-- url     : https://prove2.me/theorems/5c1b0b30-8e78-503d-b825-b90eec9db946
-- title:
--   Isolation of a fixed block of consecutive primes
-- statement:
--   Write $L(k)$ for the common-leading-coefficient sieve assertion: for any $k$ distinct integral affine forms $Qt+b+h$, $Q>0$, with no fixed prime divisor, at least two are prime for arbitrarily large integral $t$. Assume $L(k)$. Let an admissible set $H$ of size $k$ lie in $[l,u]$. There is a fixed $B\subseteq H$ of size at least two such that for every natural $M$ and integer $Y$, some $x\ge Y$ has primes in $[x+l-M,x+u+M]$ exactly $x+B$.
-- source:
--   https://hexagonmath.org/pdf/2612.03963v1#page=4 — Adnan Ahmad, Lemma 6

import Definitions.hex_22.hex_4a.Def_AhmadPrecedingGapBasics
set_option autoImplicit false

theorem PrimeGaps.isolation : ∀ {s : Finset ℤ} {k : ℕ},
  PrimeGaps.DHL k →
    s.card = k →
      PrimeGaps.Admissible s →
        ∀ {lo hi : ℤ},
          (∀ a ∈ s, lo ≤ a ∧ a ≤ hi) →
            ∃ B ⊆ s,
              B ⊆ Finset.Icc lo hi ∧
                (∃ u ∈ B, ∃ v ∈ B, u < v) ∧ ∀ (M : ℕ) (Y : ℤ), ∃ x, Y ≤ x ∧ PrimeGaps.Block B lo hi x M := by sorry
