-- Prove2me | Theorems.hex_cf.hex_bd.Thm_StationaryBipMatching_bg_core
-- name    : StationaryBipMatching.bg_core
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T04:41:35.914642+00:00
-- url     : https://prove2.me/theorems/cfbdfab9-53a2-510e-9c44-1161f20518bb
-- title:
--   Balanced Greedy beats $1-1/e$ against the reference rewards
-- statement:
--   There are constants $\zeta_0 > 0$ and $\delta > 0$ such that the following holds for every market $M$, every (TLPon)-feasible $x$, every $0 < \varepsilon < 1/10$ and every $0 < \varepsilon' < \delta$:
--   $$\mathrm{Gain}(\mathrm{BG}_{x,\varepsilon,\varepsilon'}) \ge \Big(1 - \frac1e + \zeta_0\Big) \sum_j \gamma_j\, r^\star_j.$$
--   Here $r^\star_j$ is the reference reward of Instance Transformation, or $0$ for types that are not hard.
--
--   This is the core estimate of Section 3.2: Balanced Greedy collects, from every hard type, more than a $1 - 1/e$ fraction of its reference reward rate.
-- source:
--   AmaniHamedani, Aouad, Pollner, Saberi, Improved Approximations for Stationary Bipartite Matching: Beyond Probabilistic Independence, arXiv:2411.08218v1, proof of Proposition 3.7, Section 3.2 (pp. 12-20)

import Definitions.hex_0a.hex_d9.Def_StationaryBipMatching_BalancedGreedy

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal

namespace StationaryBipMatching

open DynStochMatching.Reward

/-- Core estimate for Balanced Greedy: for `ε'` below a universal threshold, the gain is at least
`(1 − 1/e + ζ₀) Σ_j γ_j r_j`, summing the reference rewards of the hard online types. -/
theorem bg_core : ∃ ζ₀ δ : ℝ, 0 < ζ₀ ∧ 0 < δ ∧
    ∀ (m k : ℕ) (M : Market m k) (x : LPSol m k) (ε ε' : ℝ), M.onFeasible x →
      0 < ε → ε < 1 / 10 → 0 < ε' → ε' < δ →
      ((((1 - 1 / Real.exp 1 + ζ₀) * ∑ j, M.onRate j * M.rStar x ε ε' j) : ℝ) : EReal) ≤
        M.gain (rulePolicy M (M.bgRule x ε ε')) := by sorry

end StationaryBipMatching
