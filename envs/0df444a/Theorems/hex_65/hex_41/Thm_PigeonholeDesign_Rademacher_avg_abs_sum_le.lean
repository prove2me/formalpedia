-- Prove2me | Theorems.hex_65.hex_41.Thm_PigeonholeDesign_Rademacher_avg_abs_sum_le
-- name    : PigeonholeDesign.Rademacher.avg_abs_sum_le
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T01:55:51.102954+00:00
-- url     : https://prove2.me/theorems/6541b937-2b40-58d0-9903-2646ddc74551
-- title:
--   Rademacher sums over a coin-dependent set from a finite family: $\mathbb E|\sum_{t\in F}\sigma_t|\le\sqrt{2s\log(2|\mathcal A|)}$
-- statement:
--   A maximal-type Rademacher bound for a coin-dependent choice of the summation set.
--
--   Let $\mathrm{coin}=(\mathrm{coin}_0,\dots,\mathrm{coin}_{T-1})$ be uniformly distributed on $\{\mathrm{false},\mathrm{true}\}^T$ (independent fair coins), and write $\sigma_t=+1$ if $\mathrm{coin}_t=\mathrm{false}$ and $\sigma_t=-1$ if $\mathrm{coin}_t=\mathrm{true}$. Let $\mathcal A$ be a finite family of subsets of $\{0,\dots,T-1\}$, each of size at most $s$, and let $F$ be any rule that selects a set $F(\mathrm{coin})\in\mathcal A$ depending on the coins. Then
--   $$\mathbb E\Big|\sum_{t\in F(\mathrm{coin})}\sigma_t\Big|\;\le\;\sqrt{2\,s\,\log\big(2|\mathcal A|\big)}.$$
--
--   The point is that the selected set may depend on the very coins being summed, for example through a stopping time, as long as it ranges over a small family fixed in advance. In the pigeonhole design the unmatched subjects at the stopping time $\tau$ carry their own fair coins, but $\tau$ depends on those coins; this bound replaces the paper's assumption (p. ec22) that their labels are binomial and independent of $H$.
--
--   **Formalization Note** The expectation is the average over all $2^T$ coin vectors. The signs are written `if coin t then -1 else 1`. When $\mathcal A$ is nonempty the bound is finite; it follows from $\mathcal A\ni F(\mathrm{coin})$.
-- source:
--   Hoeffding, JASA 58 (1963) (exponential moment of Rademacher sums, cosh x ≤ exp(x²/2)) combined with a union bound over a finite family; used for Zhao and Zhou, arXiv:2201.12936v6, proof of Theorem 9, Component 2 (pp. ec22–ec23), in place of the conditional Bin(H,1/2) law

import Mathlib

namespace PigeonholeDesign.Rademacher

theorem avg_abs_sum_le {T : ℕ} (𝒜 : Finset (Finset (Fin T))) (s : ℕ)
    (hs : ∀ A ∈ 𝒜, A.card ≤ s) (f : (Fin T → Bool) → Finset (Fin T)) (hf : ∀ coin, f coin ∈ 𝒜) :
    (∑ coin : Fin T → Bool, |∑ t ∈ f coin, (if coin t then (-1 : ℝ) else 1)|) / 2 ^ T ≤
      Real.sqrt (2 * s * Real.log (2 * 𝒜.card)) := by sorry

end PigeonholeDesign.Rademacher
