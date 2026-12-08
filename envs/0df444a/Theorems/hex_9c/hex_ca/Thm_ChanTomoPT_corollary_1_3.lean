-- Prove2me | Theorems.hex_9c.hex_ca.Thm_ChanTomoPT_corollary_1_3
-- name    : ChanTomoPT.corollary_1_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T10:58:44.163743+00:00
-- url     : https://prove2.me/theorems/9ccab2be-b405-5786-8184-110251d64013
-- title:
--   Corollary 1.3 (corrected: r ≤ d² in the lower bound) — d-dimensional channel tomography is Θ(rd²/ε^{min{r,2}})
-- statement:
--   The query complexity of tomography of $d$-dimensional quantum channels of Kraus rank at most $r$, to within diamond norm error $\varepsilon$ or Choi trace norm error $\varepsilon$, is $\Theta(rd^2/\varepsilon^{\min\{r,2\}})$: there are $C,c,\varepsilon_0,N_0>0$ such that for all $d,r\ge1$ and $\varepsilon\in(0,1)$ some sequential tester with at most $Crd^2/\varepsilon^{\min\{r,2\}}$ queries learns the class in each norm, and, when $r\le d^2$, for $\varepsilon\in(0,\varepsilon_0]$ and $rd^2\ge N_0$ every sequential tester learning it in either norm uses at least $crd^2/\varepsilon^{\min\{r,2\}}$ queries.
--
--   Differences from the source:
--   - correction: lower half for all r → lower half for r ≤ d²; reason: the Kraus rank never exceeds d² (p. 14), so for r > d² the class equals QChan^{d²}_{d,d} and its query complexity is bounded independently of r, while r d²/ε² grows without bound; the upper half is stated for every r
--   - reading: Θ → existential constants C, c and thresholds ε ≤ ε0, r d² ≥ N0 for the lower half, chosen before d, r, ε; reason: the lower half rests on Theorems 6.1-6.2, which need the thresholds; the threshold also excludes d = 1 (a single channel)
--   - reading: query complexity (upper half) → some sequential tester with arbitrary estimates, for ε ∈ (0, 1); reason: the r = 1 upper bound comes from [HKOT23]; sequential testers include parallel ones
--   - encoding: positive integers d, r → hypotheses 1 ≤ d, 1 ≤ r; reason: Lean natural numbers include 0
--   - encoding: tomography algorithm using n queries → SeqTomography: any sequential tester (Definition 2.11, arbitrary outcome type) with arbitrary linear maps as estimates; reason: covers every adaptive coherent algorithm, as the page does
-- source:
--   K. Chen, F. Girardi, A. Oufkir, N. Yu, Z. Zhang, Quantum channel tomography: optimal bounds and a Heisenberg-to-classical phase transition, arXiv:2604.17369v2, Corollary 1.3, p. 5

import Mathlib
import Definitions.hex_4d.hex_59.Def_ChanTomoPT_Tester

open Matrix MeasureTheory
open scoped ComplexOrder

namespace ChanTomoPT

/-- **Corollary 1.3** (tomography of `d`-dimensional quantum channels; corrected: `r ≤ d²` in
the lower bound; arXiv:2604.17369v2, Corollary 1.3, p. 5). The query complexity of tomography of
`d`-dimensional quantum channels with Kraus rank at most `r`, to within either diamond norm error
`ε` or Choi trace norm error `ε`, is `Θ(r d² / ε^{min{r,2}})`.

Reading of `Θ`: absolute constants `C, c > 0` and thresholds `ε₀, N₀ > 0` chosen before `d, r, ε`.
Upper half: for every `ε ∈ (0, 1)` some sequential tester with at most `C r d² / ε^{min{r,2}}`
queries learns `QChan^r_{d,d}` in each norm. Lower half: if `ε ≤ ε₀` and `r d² ≥ N₀`, every
sequential tester (Definition 2.11) learning `QChan^r_{d,d}` in either norm uses at least
`c r d² / ε^{min{r,2}}` queries. Correction: the lower half assumes `r ≤ d²` (the Kraus rank of a
`d`-dimensional channel never exceeds `d²`, so for `r > d²` the class stops growing). The case
`d = 1` (a single channel) is excluded from the lower half by the threshold `r d² ≥ N₀`. -/
theorem corollary_1_3 :
    ∃ C c ε0 N0 : ℝ, 0 < C ∧ 0 < c ∧ 0 < ε0 ∧ 0 < N0 ∧
      ∀ d r : ℕ, 1 ≤ d → 1 ≤ r →
        (∀ ε : ℝ, 0 < ε → ε < 1 → ∃ n : ℕ, (n : ℝ) ≤ C * r * d ^ 2 / ε ^ (min r 2) ∧
          SeqTomography (QChan r d d) (fun F E => diamondDist F E) ε n ∧ SeqTomography (QChan r d d) (fun F E => choiDist F E) ε n) ∧
        (r ≤ d ^ 2 → N0 ≤ (r : ℝ) * d ^ 2 → ∀ ε : ℝ, 0 < ε → ε ≤ ε0 → ∀ n : ℕ,
          (SeqTomography (QChan r d d) (fun F E => choiDist F E) ε n ∨ SeqTomography (QChan r d d) (fun F E => diamondDist F E) ε n) →
            c * r * d ^ 2 / ε ^ (min r 2) ≤ n) := by sorry

end ChanTomoPT
