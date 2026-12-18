-- Prove2me | Theorems.hex_4f.hex_e4.Thm_WinningLimitAverage_cyclicThresholdCommitteeExists
-- name    : WinningLimitAverage.cyclicThresholdCommitteeExists
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:54:39.046569+00:00
-- url     : https://prove2.me/theorems/4fe4596c-21f3-5e93-a9fe-f3d6f5dfe643
-- title:
--   Lemma 4.3 — an $r$-cyclic-threshold committee exists with probability $1-o(1)$
-- statement:
--   Let $k\ge2$, let $n\ge1$ voters be fixed, and let $r<m$ satisfy $r=\omega(1)$ as $m\to\infty$. In an impartial culture (score model), with probability $1-o(1)$ as $m\to\infty$ there exists an $r$-cyclic-threshold committee (Definition 4.2).
--
--   Differences from the source:
--   - reading: r < m with r = ω(1) as m → ∞ → r : ℕ → ℝ with r m < m for every m and r m → ∞; reason: r must depend on m for r = ω(1) to have meaning (the proof applies it to r_0 = ln m); then 0 < r m < m for all large m, as Definition 4.2 requires
--   - encoding: S = (s_{v,a}) ∼ Unif[0,1]^{n×m} → scoreMeasure n m = product of n·m copies of Lebesgue measure restricted to [0,1]; voters Fin n, candidates Fin m; reason: same law; indices shifted to 0-based
-- source:
--   Lin, Qin, Wang, and Xia, Winning in the Limit: Average-Case Committee Selection with Many Candidates, arXiv:2602.04815v1, Lemma 4.3, printed p. 20, PDF 21

import Mathlib
import Definitions.hex_20.hex_49.Def_WinningLimitAverage_CyclicThreshold

namespace WinningLimitAverage

open Filter Topology

/-- **Lemma 4.3** (existence of an `r`-cyclic-threshold committee; arXiv:2602.04815v1, printed
p. 20, PDF 21). Let `k ≥ 2` and let `r < m` satisfy `r = ω(1)` as `m → ∞`. In an impartial culture
(score model, `n` voters), with probability `1 − o(1)` as `m → ∞` there exists an
`r`-cyclic-threshold committee.

**Formalization Note** `r` depends on `m` (`r : ℕ → ℝ`): `r m < m` for every `m` and
`r m → ∞` (`r = ω(1)`); hence `0 < r m < m` for all large `m`, as Definition 4.2 requires. -/
theorem cyclicThresholdCommitteeExists (n k : ℕ) (hn : 0 < n) (hk : 2 ≤ k) (r : ℕ → ℝ)
    (hr_lt : ∀ m : ℕ, r m < m) (hr : Tendsto r atTop atTop) :
    Tendsto (fun m : ℕ => scoreProb n m
      {s | ∃ c : Fin k → Fin m, IsCyclicThresholdCommittee n m k (r m) s c}) atTop (𝓝 1) := by sorry

end WinningLimitAverage
