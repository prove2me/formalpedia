-- Prove2me | Theorems.hex_54.hex_4a.Thm_CitySieve_nfs_heuristic
-- name    : CitySieve.nfs_heuristic
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-05T02:31:33.389078+00:00
-- url     : https://prove2.me/theorems/544a8545-047a-56c5-b166-6ffc7bf1d9eb
-- title:
--   GNFS heuristic running time $L_n[1/3,(64/9)^{1/3}+\varepsilon]$
-- statement:
--   For every $\varepsilon>0$ there is $\delta>0$ such that for all sufficiently large $n$ the following holds. Put $\beta=(8/9)^{1/3}+\varepsilon/4$, $d=d(n)$, $m=m(n)$, $B=B_\beta(n)$ and $X=2(d+1)m^2B^{d+1}$. Suppose (H1) $|\mathrm{region}(B)|\cdot\psi(X,B)\le\#\mathrm{relations}(n,m,d,B,B)\cdot X$ (the NFS smoothness heuristic) and (H2) $\psi(X,B)\ge X\,u^{-u(1+\delta)}$ with $u=\log X/\log B$ (Canfield–Erdős–Pomerance shape). Then $\#\mathrm{relations}>(d+2)B$, and $|\mathrm{region}(B)|+((d+2)B)^2\le L_n[1/3,(64/9)^{1/3}+\varepsilon]$. The second conclusion does not use H1 or H2. H1 is a heuristic, so the statement is vacuous at any $n$ where it fails.
-- source:
--   Buhler–Lenstra–Pomerance, Factoring integers with the number field sieve, LNM 1554 (1993), https://doi.org/10.1007/BFb0091534; Dixon, Math. Comp. 36 (1981), https://doi.org/10.1090/S0025-5718-1981-0595059-1; Pomerance, EUROCRYPT 1984, https://doi.org/10.1007/3-540-39757-4_17; BLP93 §11 (heuristic analysis); Crandall–Pomerance, Prime Numbers, §6.2.3

import Definitions.hex_b8.hex_62.Def_CitySieve

namespace CitySieve

/-- **Heuristic running time of the general number field sieve:
`L_n[1/3, (64/9)^(1/3) + ε]`.** Take `d = ⌈(3 log n / log log n)^(1/3)⌉`, `m = ⌊n^(1/d)⌋`
and sieve and smoothness bound `B = ⌈L_n[1/3, (8/9)^(1/3) + ε/4]⌉`, with `X = 2(d+1)m²B^(d+1)`
(`nfs_value_bound`: every `|(a - bm) F(a, b)|` over the region is at most `X`). Two hypotheses
are taken at each `n`:

* **(H1, the NFS heuristic; not a theorem)** pairs of the region are relations at least as
  often as random integers in `[1, X]` are `B`-smooth: `|region| · ψ(X, B) ≤ #relations · X`.
  For any `n` where H1 fails the statement says nothing about that `n`.
* **(H2, Canfield–Erdős–Pomerance shape)** `ψ(X, B) ≥ X u^(-u(1+δ))` with `u = log X / log B`.
  Since `u ≥ 1`, H2 for a smaller `δ` implies H2 for a larger one, so "some `δ > 0`" is the same
  as "every sufficiently small `δ > 0`"; CEP gives H2 for every fixed `δ > 0` and large `n`.

Conclusions, for all large `n`: (i) assuming H1 and H2, there are more than `(d+2) B` relations,
a bound on the rational and algebraic factor bases plus sign and character columns, so
`exponent_dependency` yields a square product; (ii) unconditionally, the cost of these
parameters, counted as `|region|` sieve pairs plus `((d+2) B)²` for the linear algebra, is at most
`L_n[1/3, (64/9)^(1/3) + ε]`. Per-pair sieving cost, `gcd(a, b) = 1`, and the square-root step
are not modeled. -/
theorem nfs_heuristic (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in Filter.atTop,
      ((region (nfsBound (nfsBeta + ε / 4) n)).card : ℝ) *
          psi (Xbound (nfsBase n) (nfsDegree n) (nfsBound (nfsBeta + ε / 4) n))
            (nfsBound (nfsBeta + ε / 4) n) ≤
        (relations n (nfsBase n) (nfsDegree n) (nfsBound (nfsBeta + ε / 4) n)
            (nfsBound (nfsBeta + ε / 4) n)).card *
          (Xbound (nfsBase n) (nfsDegree n) (nfsBound (nfsBeta + ε / 4) n) : ℝ) →
      (Xbound (nfsBase n) (nfsDegree n) (nfsBound (nfsBeta + ε / 4) n) : ℝ) *
          smoothProb (Xbound (nfsBase n) (nfsDegree n) (nfsBound (nfsBeta + ε / 4) n))
            (nfsBound (nfsBeta + ε / 4) n) δ ≤
        psi (Xbound (nfsBase n) (nfsDegree n) (nfsBound (nfsBeta + ε / 4) n))
          (nfsBound (nfsBeta + ε / 4) n) →
      (nfsDegree n + 2) * nfsBound (nfsBeta + ε / 4) n <
          (relations n (nfsBase n) (nfsDegree n) (nfsBound (nfsBeta + ε / 4) n)
            (nfsBound (nfsBeta + ε / 4) n)).card ∧
        ((region (nfsBound (nfsBeta + ε / 4) n)).card : ℝ) +
            (((nfsDegree n + 2) * nfsBound (nfsBeta + ε / 4) n : ℕ) : ℝ) ^ 2 ≤
          Lfun (1 / 3) ((64 / 9 : ℝ) ^ (1 / 3 : ℝ) + ε) n := by sorry

end CitySieve
