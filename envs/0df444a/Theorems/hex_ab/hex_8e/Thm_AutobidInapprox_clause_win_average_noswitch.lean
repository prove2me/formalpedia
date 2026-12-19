-- Prove2me | Theorems.hex_ab.hex_8e.Thm_AutobidInapprox_clause_win_average_noswitch
-- name    : AutobidInapprox.clause_win_average_noswitch
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T12:58:44.807094+00:00
-- url     : https://prove2.me/theorems/ab8e7269-8d54-5fe4-a9f1-9845314baeb5
-- title:
--   Average win bound (19) for a clause autobidder: contrary case
-- statement:
--   This is the contrary case of inequality (19) in the proof of Theorem 4.9 (p. 35), which the paper says "can be treated similarly". Here there is no time after which the clause autobidder's value-to-payment ratio stays at least $1+s$: its ratio is below $1+s$ at the last round.
--
--   Let $\varepsilon\ge 0$ and $s, M\in\mathbb R$ with
--   $$c=(1+s)(1+\varepsilon)-\frac{1+\varepsilon}{M}\ge 1 .$$
--   For rounds $\tau=1,\dots,T$, let $x^{(\tau)}\le 1$ be the fraction of the incumbent clause item won by the clause autobidder, and let $p^{(\tau)}$ be the price it pays for its clause item. Suppose inequality (20) holds over the whole horizon:
--   $$(1+\varepsilon)T+\frac{1+\varepsilon}{M}\sum_{\tau=1}^{T}x^{(\tau)}<(1+s)\Bigl(\sum_{\tau=1}^{T}p^{(\tau)}+(1+\varepsilon)\sum_{\tau=1}^{T}x^{(\tau)}\Bigr).$$
--   Then
--   $$\sum_{\tau=1}^{T}x^{(\tau)}\ \ge\ T-(1+s)\sum_{\tau=1}^{T}p^{(\tau)}-(c-1)\,T .$$
--
--   Dividing by $T$ gives (19) in this case, since $c-1=\Theta(\varepsilon)$ for $M=1/\varepsilon$ and $s=\Theta(\varepsilon)$. Together with [the main case](p2m:theorem/8db7c3b8-e093-5202-93a0-c79f46f2e7d8), this covers the case analysis behind (19).
-- source:
--   Anagnostides, Gemp, Piliouras, Spendlove, arXiv:2602.09110v1, proof of Theorem 4.9, p. 35 (inequality (19); 'the contrary case can be treated similarly', using (20) on [1, T])

import Mathlib

namespace AutobidInapprox

/-- **Average win bound (19), contrary case** (arXiv:2602.09110v1, proof of Theorem 4.9, p. 35: "the
contrary case can be treated similarly"). If the clause autobidder's value-to-payment ratio is below
`1+s` at the last round, inequality (20) holds over the whole horizon `1, …, T`, and then
`Σ_τ x^{(τ)} ≥ T − (1+s) Σ_τ p^{(τ)} − (c − 1) T` with `c = (1+s)(1+ε) − (1+ε)/M ≥ 1`. -/
theorem clause_win_average_noswitch (ε s M : ℝ) (T : ℕ) (x p : ℕ → ℝ)
    (hx1 : ∀ τ ∈ Finset.Icc 1 T, x τ ≤ 1) (hε : 0 ≤ ε)
    (hc : 1 ≤ (1 + s) * (1 + ε) - (1 + ε) / M)
    (h20 : (1 + ε) * T + (1 + ε) / M * ∑ τ ∈ Finset.Icc 1 T, x τ <
      (1 + s) * (∑ τ ∈ Finset.Icc 1 T, p τ + (1 + ε) * ∑ τ ∈ Finset.Icc 1 T, x τ)) :
    (T : ℝ) - (1 + s) * ∑ τ ∈ Finset.Icc 1 T, p τ
        - ((1 + s) * (1 + ε) - (1 + ε) / M - 1) * T ≤ ∑ τ ∈ Finset.Icc 1 T, x τ := by
  sorry

end AutobidInapprox
