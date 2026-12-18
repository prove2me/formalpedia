-- Prove2me | Theorems.hex_bb.hex_e7.Thm_WinningLimitAverage_alphaDominatingThresholdManyCandidates
-- name    : WinningLimitAverage.alphaDominatingThresholdManyCandidates
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:55:13.424611+00:00
-- url     : https://prove2.me/theorems/bbe7c51e-97e5-5819-9539-17b51df2f030
-- title:
--   Theorem 4.1 — sharp $\alpha$-dominating threshold $(k-1)/(2k)$ as $m\to\infty$
-- statement:
--   For all constants $k\in\mathbb N^+$ and $\alpha\in[0,1]$ there exists $N\in\mathbb N$ such that for every $n>N$,
--   $$\lim_{m\to\infty}g_{\alpha,k}(n,m)=\begin{cases}1&\text{if }\alpha<\frac{k-1}{2k},\\0&\text{if }\alpha>\frac{k-1}{2k}.\end{cases}$$
--   The case $\alpha=\frac{k-1}{2k}$ is not claimed.
--
--   Differences from the source:
--   - encoding: profiles of n voters over candidates [m]; IC(n,m) draws each ranking i.i.d. uniformly from the m! orders → Profile n m = Fin n → Perm (Fin m) (position maps, 0 = best); icProb = (number of profiles in the event)/(m!)^n; reason: the product of n uniform distributions on Perm(m) is the uniform distribution on the (m!)^n profiles; same instances
-- source:
--   Lin, Qin, Wang, and Xia, Winning in the Limit: Average-Case Committee Selection with Many Candidates, arXiv:2602.04815v1, Theorem 4.1, printed p. 19, PDF 20

import Mathlib
import Definitions.hex_78.hex_b3.Def_WinningLimitAverage_ImpartialCulture

namespace WinningLimitAverage

open Filter Topology

/-- **Theorem 4.1** (arXiv:2602.04815v1, printed p. 19, PDF 20). For all constants `k ∈ ℕ⁺` and
`α ∈ [0, 1]` there exists `N ∈ ℕ` such that for every `n > N`,
`lim_{m→∞} g_{α,k}(n, m) = 1` if `α < (k−1)/(2k)` and `= 0` if `α > (k−1)/(2k)`.
(Equality `α = (k−1)/(2k)` is not claimed.) -/
theorem alphaDominatingThresholdManyCandidates (k : ℕ) (hk : 0 < k) (α : ℝ) (hα0 : 0 ≤ α)
    (hα1 : α ≤ 1) :
    ∃ N : ℕ, ∀ n : ℕ, N < n →
      (α < ((k : ℝ) - 1) / (2 * k) →
        Tendsto (fun m : ℕ => dominatingProb α k n m) atTop (𝓝 1)) ∧
      (((k : ℝ) - 1) / (2 * k) < α →
        Tendsto (fun m : ℕ => dominatingProb α k n m) atTop (𝓝 0)) := by sorry

end WinningLimitAverage
