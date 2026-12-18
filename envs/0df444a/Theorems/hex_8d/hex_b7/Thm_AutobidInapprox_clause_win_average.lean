-- Prove2me | Theorems.hex_8d.hex_b7.Thm_AutobidInapprox_clause_win_average
-- name    : AutobidInapprox.clause_win_average
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T12:08:10.705013+00:00
-- url     : https://prove2.me/theorems/8db7c3b8-e093-5202-93a0-c79f46f2e7d8
-- title:
--   Average win bound (19) for a clause autobidder
-- statement:
--   This is inequality (19) in the proof of Theorem 4.9, in its main case, with every error term written out. It says that a clause autobidder wins almost all of its incumbent clause item, up to the payments it makes for its clause item.
--
--   Let $\varepsilon\ge 0$, $s\ge 0$ and $M\ne 0$, and set
--   $$c=(1+s)(1+\varepsilon)-\frac{1+\varepsilon}{M},\qquad c\ge 1 .$$
--   Fix rounds $1,\dots,T$ and an index $t_0$ with $t_0+1\le T$. Write $t_1=t_0+1$; it is the first time after which the clause autobidder's value-to-payment ratio stays at least $1+s$. For each round $\tau$, let $x^{(\tau)}\in[0,1]$ be the fraction of the incumbent clause item won by the clause autobidder, and let $p^{(\tau)}\ge 0$ be the price it pays for its clause item. Assume:
--
--   1. inequality (20) on the rounds before $t_1$,
--   $$(1+\varepsilon)t_0+\frac{1+\varepsilon}{M}\sum_{\tau=1}^{t_0}x^{(\tau)}<(1+s)\Bigl(\sum_{\tau=1}^{t_0}p^{(\tau)}+(1+\varepsilon)\sum_{\tau=1}^{t_0}x^{(\tau)}\Bigr);$$
--
--   2. the tail bound after $t_1$,
--   $$\sum_{\tau=t_1+1}^{T}\bigl(1-x^{(\tau)}\bigr)\le 2\varepsilon T .$$
--
--   Then
--   $$\sum_{\tau=1}^{T}x^{(\tau)}\ \ge\ T-(1+s)\sum_{\tau=1}^{T}p^{(\tau)}-\bigl(c-1+2\varepsilon\bigr)T-1 .$$
--
--   Dividing by $T$ gives (19), $\frac1T\sum_\tau x^{(\tau)}\ge 1-\frac1T\sum_\tau p^{(\tau)}-\Theta(\varepsilon)$: with $M=1/\varepsilon$ and $s=\Theta(\varepsilon)$ we have $c-1=\Theta(\varepsilon)$, and the extra terms $s\cdot\frac1T\sum_\tau p^{(\tau)}$ and $1/T$ are lower order. The proof of Theorem 4.9 then combines (19) with Corollary 4.4 to bound the welfare of the sequence by the number of satisfied clauses.
-- source:
--   Anagnostides, Gemp, Piliouras, Spendlove, arXiv:2602.09110v1, proof of Theorem 4.9, pp. 35-36, inequality (19) derived from (20) and the bound sum_{t>t1}(1-x) <= 2 eps T

import Mathlib

namespace AutobidInapprox

/-- **Average win bound (19) for a clause autobidder** (arXiv:2602.09110v1, proof of Theorem 4.9,
pp. 35-36), main case with explicit error terms. Rounds `1, …, t₀` precede the time `t₁ = t₀ + 1`
after which the clause autobidder's value-to-payment ratio stays at least `1+s`. Inequality (20)
on the first `t₀` rounds and the tail bound `Σ_{τ ≥ t₁+1} (1 − x^{(τ)}) ≤ 2εT` together give
`Σ_τ x^{(τ)} ≥ T − (1+s) Σ_τ p^{(τ)} − (c − 1 + 2ε) T − 1` with `c = (1+s)(1+ε) − (1+ε)/M ≥ 1`. -/
theorem clause_win_average (ε s M : ℝ) (t₀ T : ℕ) (x p : ℕ → ℝ) (hT : t₀ + 1 ≤ T)
    (hx0 : ∀ τ ∈ Finset.Icc 1 T, 0 ≤ x τ) (hx1 : ∀ τ ∈ Finset.Icc 1 T, x τ ≤ 1)
    (hp : ∀ τ ∈ Finset.Icc 1 T, 0 ≤ p τ) (hε : 0 ≤ ε) (hs : 0 ≤ s)
    (hc : 1 ≤ (1 + s) * (1 + ε) - (1 + ε) / M)
    (h20 : (1 + ε) * t₀ + (1 + ε) / M * ∑ τ ∈ Finset.Icc 1 t₀, x τ <
      (1 + s) * (∑ τ ∈ Finset.Icc 1 t₀, p τ + (1 + ε) * ∑ τ ∈ Finset.Icc 1 t₀, x τ))
    (htail : ∑ τ ∈ Finset.Icc (t₀ + 2) T, (1 - x τ) ≤ 2 * ε * T) :
    (T : ℝ) - (1 + s) * ∑ τ ∈ Finset.Icc 1 T, p τ
        - ((1 + s) * (1 + ε) - (1 + ε) / M - 1 + 2 * ε) * T - 1 ≤ ∑ τ ∈ Finset.Icc 1 T, x τ := by
  sorry

end AutobidInapprox
