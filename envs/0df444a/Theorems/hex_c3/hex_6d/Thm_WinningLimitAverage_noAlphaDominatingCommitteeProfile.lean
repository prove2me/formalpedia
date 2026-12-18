-- Prove2me | Theorems.hex_c3.hex_6d.Thm_WinningLimitAverage_noAlphaDominatingCommitteeProfile
-- name    : WinningLimitAverage.noAlphaDominatingCommitteeProfile
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:53:49.618158+00:00
-- url     : https://prove2.me/theorems/c36d69d7-66ae-5de2-bfac-891160d730d8
-- title:
--   Corollary 1.3 — for $\alpha>(k-1)/(2k)$ some profile has no $\alpha$-dominating $k$-committee
-- statement:
--   For all constants $\alpha\in[0,1]$ and $k\in\mathbb N^+$ with $\alpha>\frac{k-1}{2k}$, there exist $n$, $m\ge k$ and a preference profile with $n$ voters and $m$ candidates in which no $\alpha$-dominating committee of size $k$ exists.
--
--   Differences from the source:
--   - reading: there exists a preference profile (n and m not stated) → ∃ n m with k ≤ m and a profile P : Profile n m; reason: with m < k there is no k-committee and the claim would hold vacuously; the corollary is derived from Theorem 4.1 for large n and m (printed p. 3), where m ≥ k
--   - encoding: profiles of n voters over candidates [m]; IC(n,m) draws each ranking i.i.d. uniformly from the m! orders → Profile n m = Fin n → Perm (Fin m) (position maps, 0 = best); icProb = (number of profiles in the event)/(m!)^n; reason: the product of n uniform distributions on Perm(m) is the uniform distribution on the (m!)^n profiles; same instances
-- source:
--   Lin, Qin, Wang, and Xia, Winning in the Limit: Average-Case Committee Selection with Many Candidates, arXiv:2602.04815v1, Corollary 1.3, printed p. 3, PDF 4

import Mathlib
import Definitions.hex_7f.hex_cf.Def_WinningLimitAverage_Profile

namespace WinningLimitAverage

/-- **Corollary 1.3** (arXiv:2602.04815v1, printed p. 3, PDF 4). For all constants `α ∈ [0, 1]` and
`k ∈ ℕ⁺` with `α > (k−1)/(2k)`, there exists a preference profile in which no `α`-dominating
`k`-committee exists.

**Formalization Note** The profile has some `n` voters and `m ≥ k` candidates: with fewer than `k`
candidates there is no `k`-committee at all, which would make the statement empty. -/
theorem noAlphaDominatingCommitteeProfile (α : ℝ) (k : ℕ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hk : 0 < k) (hα : ((k : ℝ) - 1) / (2 * k) < α) :
    ∃ n m : ℕ, k ≤ m ∧ ∃ P : Profile n m,
      ∀ S : Finset (Fin m), S.card = k → ¬ IsAlphaDominating P α S := by sorry

end WinningLimitAverage
