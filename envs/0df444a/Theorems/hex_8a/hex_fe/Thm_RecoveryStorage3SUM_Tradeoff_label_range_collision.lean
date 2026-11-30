-- Prove2me | Theorems.hex_8a.hex_fe.Thm_RecoveryStorage3SUM_Tradeoff_label_range_collision
-- name    : RecoveryStorage3SUM.Tradeoff.label_range_collision
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T10:59:01.511315+00:00
-- url     : https://prove2.me/theorems/8afec6e5-a642-587b-8970-7ba0c3c21267
-- title:
--   Claim 4.2: labels with $\le2$ preimages contribute $\le 1/p$ to $q(f)$
-- statement:
--   The labels contribute at most $1/p$ to the collision probability, from the last sentence of the proof of Claim 4.2, Section 4.1, p.10.
--
--   Let $p\ge1$ and let $m(r)\in\mathbb N$ for $r\in[p,2p)$. If $m(r)\le2$ for every such $r$, then
--
--   $$\sum_{r=p}^{2p-1}\Bigl(\frac{m(r)}{2p}\Bigr)^2\le\frac1p .$$
--
--   In Claim 4.2, $m(r)=|f^{-1}(r)|$ is the number of preimages of the label $r$ under the padded self-map $f=G^{(k)}_i$ of $[2p]$. For $r\notin[p]$, $f^{-1}(r)$ has at most two elements: one dummy and one marked pair. Together with $q(f)=\sum_{r\in[2p]}(|f^{-1}(r)|/2p)^2$ and $|f^{-1}(r)|=d_{i,r}$ for $r\in[p]$, this gives the bound $q(f)\le1/p+\sum_{r\in[p]}d_{i,r}^2/4p^2$ of Claim 4.2.
-- source:
--   Recovery Beats Storage: Improved Space for Preprocessed 3SUM, Section 4.1, proof of Claim 4.2 ('for r not in [p], f^{-1}(r) has at most two preimages (one dummy and one marked pair)'), p.10

import Mathlib

namespace RecoveryStorage3SUM.Tradeoff

/-- Proof of Claim 4.2, last sentence, p.10: if every label `r ∈ [p, 2p)` has at most two
preimages, `m r ≤ 2` (one dummy and one marked pair), then the labels contribute at most `1/p`
to the collision probability: `∑_{r ∈ [p,2p)} (m r / 2p)^2 ≤ 1/p`. -/
theorem label_range_collision (p : ℕ) (hp : 0 < p) (m : ℕ → ℕ)
    (hm : ∀ r ∈ Finset.Ico p (2 * p), m r ≤ 2) :
    (∑ r ∈ Finset.Ico p (2 * p), ((m r : ℝ) / (2 * p)) ^ 2) ≤ (1 : ℝ) / p := by sorry

end RecoveryStorage3SUM.Tradeoff
