-- Prove2me | Theorems.hex_af.hex_5c.Thm_PrimeGaps_chen_isolation_bounds
-- name    : PrimeGaps.chen_isolation_bounds
-- status  : Proved
-- author  : @adnan.ahmad
-- created : 2026-12-19T00:46:18.709629+00:00
-- url     : https://prove2.me/theorems/af5cd1e6-6fb1-5d63-ab1c-1dfaeb61fe8f
-- title:
--   Quantitative two-sided isolation for Chen pairs
-- statement:
--   Let $C(x,M)$ count primes $p\le x$ for which $p+2$ has at most two prime factors counted with multiplicity and the $M$ integers immediately before $p$ and after $p+2$ are all composite. Assume the arithmetic-progression estimate from Lewulis: for each $A>0$, uniformly for $1\le Q\le(\log x)^A$, the number of Chen primes $p\le x$ with $Q\mid p+1$ is bounded below by a positive constant times $x/(Q\log^2 x)$ for all sufficiently large $x$. Assume also the upper asymptotic estimate for the primorial, $\log\prod_{\ell\le y,\ \ell\ {\rm prime}}\ell\le(1+o(1))y$. The fixed-margin bound follows from the progression estimate alone. Under both estimates, the growing-margin bound has exponent $2+c+\varepsilon$ as in Proposition 8.
-- source:
--   https://hexagonmath.org/pdf/2612.03963v1#page=5 — Adnan Ahmad, Proposition 8

import Definitions.hex_22.hex_4a.Def_AhmadPrecedingGapBasics
set_option autoImplicit false

theorem PrimeGaps.chen_isolation_bounds : (PrimeGaps.LewulisAP → ∀ (M : ℕ), PrimeGaps.ChenLower (fun x => M) 2) ∧
  (PrimeGaps.LewulisAP →
    PrimeGaps.PrimorialPNT → ∀ (c ε : ℝ), 0 < c → 0 < ε → PrimeGaps.ChenLower (PrimeGaps.margin c) (2 + c + ε)) := by sorry
