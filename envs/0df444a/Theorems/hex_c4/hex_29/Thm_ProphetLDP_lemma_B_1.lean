-- Prove2me | Theorems.hex_c4.hex_29.Thm_ProphetLDP_lemma_B_1
-- name    : ProphetLDP.lemma_B_1
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T19:16:51.161047+00:00
-- url     : https://prove2.me/theorems/c42942ff-3362-5e4f-aea7-e75448a3604a
-- title:
--   Lemma B.1 — elementary inequality (22) behind Proposition 5.2
-- statement:
--   Let $p\in(0,1)$, $r\in[0,1]$, $\alpha=\frac{pr}{p+(1-p)r}$ and $\lambda=1-\frac{\alpha}{p}\ \big(=1-\frac{r}{p+(1-p)r}\big)$. Then for every $y\ge0$,
--   $$\lambda r+(1-\lambda)\big(p\max\{y,r\}+(1-p)\min\{y,r\}\big)\ \ge\ \alpha\max\{y,1\}.$$
--
--   Differences from the source:
--   none.
-- source:
--   Azize, Molina, Richard and Perchet, Prophet Inequalities under Local Differential Privacy, arXiv:2606.21524v1, Lemma B.1, p. 23

import Mathlib

namespace ProphetLDP

/-- **Lemma B.1** (Azize, Molina, Richard and Perchet, *Prophet Inequalities under Local
Differential Privacy*, arXiv:2606.21524v1, Lemma B.1, p. 23, PDF 24).

"Let `p ∈ (0, 1)` and `r ∈ [0, 1]`. For `α := pr/(p + (1 − p)r)`, `λ := 1 − α/p = 1 − r/(p + (1 − p)r)`, we have
for all `y ≥ 0` the following inequality, `λr + (1 − λ)(p max{y, r} + (1 − p) min{y, r}) ≥ α max{y, 1}` (22)."

**Formalization Note.** A real inequality; `lam` is the paper's `λ`, defined as `1 − α/p` (equal to
`1 − r/(p + (1 − p)r)` since `p > 0`; the denominator `p + (1 − p)r ≥ p > 0`). -/
theorem lemma_B_1 (p r : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (y : ℝ) (hy : 0 ≤ y) :
    let α := p * r / (p + (1 - p) * r)
    let lam := 1 - α / p
    α * max y 1 ≤ lam * r + (1 - lam) * (p * max y r + (1 - p) * min y r) := by sorry

end ProphetLDP
