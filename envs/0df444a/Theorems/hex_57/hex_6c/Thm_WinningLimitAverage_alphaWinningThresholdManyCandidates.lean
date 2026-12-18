-- Prove2me | Theorems.hex_57.hex_6c.Thm_WinningLimitAverage_alphaWinningThresholdManyCandidates
-- name    : WinningLimitAverage.alphaWinningThresholdManyCandidates
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:54:40.243741+00:00
-- url     : https://prove2.me/theorems/576c384e-d520-5c31-88fb-851ba05895d8
-- title:
--   Theorem 3.1 — sharp $\alpha$-winning threshold $(k-1)/k$ as $m\to\infty$
-- statement:
--   For all constants $k\in\mathbb N^+$ and $\alpha\in[0,1]$ there exists $N\in\mathbb N$ such that for every $n>N$,
--   $$\lim_{m\to\infty}f_{\alpha,k}(n,m)=\begin{cases}1&\text{if }\alpha<\frac{k-1}{k},\\0&\text{if }\alpha>\frac{k-1}{k}.\end{cases}$$
--   The case $\alpha=\frac{k-1}{k}$ is not claimed.
--
--   Differences from the source:
--   - encoding: profiles of n voters over candidates [m]; IC(n,m) draws each ranking i.i.d. uniformly from the m! orders → Profile n m = Fin n → Perm (Fin m) (position maps, 0 = best); icProb = (number of profiles in the event)/(m!)^n; reason: the product of n uniform distributions on Perm(m) is the uniform distribution on the (m!)^n profiles; same instances
-- source:
--   Lin, Qin, Wang, and Xia, Winning in the Limit: Average-Case Committee Selection with Many Candidates, arXiv:2602.04815v1, Theorem 3.1, printed p. 8, PDF 9

import Mathlib
import Definitions.hex_78.hex_b3.Def_WinningLimitAverage_ImpartialCulture

namespace WinningLimitAverage

open Filter Topology

/-- **Theorem 3.1** (arXiv:2602.04815v1, printed p. 8, PDF 9). For all constants `k ∈ ℕ⁺` and
`α ∈ [0, 1]` there exists `N ∈ ℕ` such that for every `n > N`,
`lim_{m→∞} f_{α,k}(n, m) = 1` if `α < (k−1)/k` and `= 0` if `α > (k−1)/k`.
(Equality `α = (k−1)/k` is not claimed.) -/
theorem alphaWinningThresholdManyCandidates (k : ℕ) (hk : 0 < k) (α : ℝ) (hα0 : 0 ≤ α)
    (hα1 : α ≤ 1) :
    ∃ N : ℕ, ∀ n : ℕ, N < n →
      (α < ((k : ℝ) - 1) / k → Tendsto (fun m : ℕ => winningProb α k n m) atTop (𝓝 1)) ∧
      (((k : ℝ) - 1) / k < α → Tendsto (fun m : ℕ => winningProb α k n m) atTop (𝓝 0)) := by sorry

end WinningLimitAverage
