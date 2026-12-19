-- Prove2me | Theorems.hex_ce.hex_15.Thm_AutobidInapprox_log_gap_arith
-- name    : AutobidInapprox.log_gap_arith
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T18:59:37.928935+00:00
-- url     : https://prove2.me/theorems/ce15cec9-c202-56a4-99c4-56376813a99b
-- title:
--   Corollary 3.11 bookkeeping: $|\Sigma|\le e^{1/\delta}$ gives $\log(nk)\le 2\log(C|E|)+2/\delta$
-- statement:
--   This is the size bookkeeping that turns the constant-factor revenue gap of Theorem 3.10 into the logarithmic factor of Corollary 3.11.
--
--   The instance built in the reduction contains $O(|E||\Sigma|)$ autobidders and items. Let $C,|E|,|\Sigma|>0$, let $n,k>0$ be the numbers of autobidders and items with
--   $$n\le C|E||\Sigma|,\qquad k\le C|E||\Sigma|,$$
--   and suppose the alphabet obeys $|\Sigma|\le e^{1/\delta}$ for some $\delta>0$, as permitted by Theorem 3.4 (Moshkovitz–Raz). Then
--   $$\log(nk)\ \le\ 2\log(C|E|)+\frac2\delta,\qquad\text{hence}\qquad \frac{1}{3\delta}\ \ge\ \frac{\log(nk)-2\log(C|E|)}{6}.$$
--
--   In the soundness case revenue is at most $3\delta|E|$, while in the completeness case it is at least $|E|$. The gap $1/(3\delta)$ therefore grows linearly in $\log(nk)$ once $1/\delta$ dominates $\log(C|E|)$. Theorem 3.4 permits $\delta$ as small as inverse-logarithmic while keeping the instance polynomial, and this is the logarithmic inapproximability $\log^{\Omega(1)}(nk)$ of Corollary 3.11.
-- source:
--   Anagnostides, Gemp, Piliouras, Spendlove, arXiv:2602.09110v1, paragraph before Corollary 3.11 (p. 15: 'The instance we have constructed contains O(|E||Sigma|) autobidders and items ... |Sigma| <= exp(1/delta) (Theorem 3.4)')

import Mathlib

namespace AutobidInapprox

/-- **Size bookkeeping behind Corollary 3.11** (arXiv:2602.09110v1, p. 15). If the instance has
`n ≤ C|E||Σ|` autobidders and `k ≤ C|E||Σ|` items and the alphabet obeys `|Σ| ≤ exp(1/δ)`
(Theorem 3.4), then `log(nk) ≤ 2 log(C|E|) + 2/δ`; hence the revenue gap `1/(3δ)` of Theorem 3.10 is
at least `(log(nk) − 2 log(C|E|))/6`, which is logarithmic in `nk` once `1/δ` dominates `log(C|E|)`. -/
theorem log_gap_arith (δ C E s n k : ℝ) (hδ : 0 < δ) (hC : 0 < C) (hE : 0 < E) (hs : 0 < s)
    (hn : 0 < n) (hk : 0 < k) (hnb : n ≤ C * E * s) (hkb : k ≤ C * E * s)
    (hsig : s ≤ Real.exp (1 / δ)) :
    Real.log (n * k) ≤ 2 * Real.log (C * E) + 2 / δ ∧
      (Real.log (n * k) - 2 * Real.log (C * E)) / 6 ≤ 1 / (3 * δ) := by sorry

end AutobidInapprox
