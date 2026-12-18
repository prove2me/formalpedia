-- Prove2me | Theorems.hex_6f.hex_6f.Thm_WinningLimitAverage_noCandidateTwoSupportersAgainstAll
-- name    : WinningLimitAverage.noCandidateTwoSupportersAgainstAll
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:54:41.563281+00:00
-- url     : https://prove2.me/theorems/6f6fbfa1-d783-5226-9369-9887e31d0098
-- title:
--   Lemma 3.2 — no candidate keeps two supporters against every opponent as $m\to\infty$
-- statement:
--   For every $n\in\mathbb N^+$,
--   $$\lim_{m\to\infty}\Pr_{\mathcal P\sim\mathrm{IC}(n,m)}\big[\exists a\in[m]\ \text{s.t.}\ \forall b\in[m]\setminus\{a\},\ |a\succ_{\mathcal P}b|\ge2\big]=0.$$
--
--   Differences from the source:
--   - encoding: profiles of n voters over candidates [m]; IC(n,m) draws each ranking i.i.d. uniformly from the m! orders → Profile n m = Fin n → Perm (Fin m) (position maps, 0 = best); icProb = (number of profiles in the event)/(m!)^n; reason: the product of n uniform distributions on Perm(m) is the uniform distribution on the (m!)^n profiles; same instances
-- source:
--   Lin, Qin, Wang, and Xia, Winning in the Limit: Average-Case Committee Selection with Many Candidates, arXiv:2602.04815v1, Lemma 3.2, printed p. 8, PDF 9

import Mathlib
import Definitions.hex_78.hex_b3.Def_WinningLimitAverage_ImpartialCulture

namespace WinningLimitAverage

open Filter Topology

/-- **Lemma 3.2** (Lin, Qin, Wang, Xia, arXiv:2602.04815v1, printed p. 8, PDF 9). For every
`n ∈ ℕ⁺`,
`lim_{m→∞} Pr_{𝒫∼IC(n,m)}[∃ a ∈ [m] s.t. ∀ b ∈ [m] ∖ {a}, |a ≻_𝒫 b| ≥ 2] = 0`. -/
theorem noCandidateTwoSupportersAgainstAll (n : ℕ) (hn : 0 < n) :
    Tendsto (fun m : ℕ => icProb n m fun P =>
      ∃ a : Fin m, ∀ b : Fin m, b ≠ a → 2 ≤ (prefVoters P a b).card) atTop (𝓝 0) := by sorry

end WinningLimitAverage
