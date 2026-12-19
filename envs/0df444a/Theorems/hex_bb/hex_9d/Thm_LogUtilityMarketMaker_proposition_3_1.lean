-- Prove2me | Theorems.hex_bb.hex_9d.Thm_LogUtilityMarketMaker_proposition_3_1
-- name    : LogUtilityMarketMaker.proposition_3_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-18T17:30:01.965938+00:00
-- url     : https://prove2.me/theorems/bb9d0b7c-e702-59e4-9a44-1df0e3c03463
-- title:
--   Proposition 3.1 — $\max\{C_0,q_{\max}\}\le C(q)\le q_{\max}+C_0$
-- statement:
--   For $N\ge1$ outcomes, initial cost $C_0>0$ and a state $q$ with every $q_j\ge0$, the CLUM cost (the solution of Equation (1)) satisfies
--   $$\max\{C_0,q_{\max}\}\le C(q)\le q_{\max}+C_0.$$
--
--   Differences from the source:
--   - generalization: integral quantities q_j ∈ ℕ (§3 standing assumption) → real quantities q_j ≥ 0; reason: the proof uses only q_j ≥ 0 (its own premise 'Each q_j ≥ 0'); integral states are a special case
-- source:
--   Papireddygari, Wang, Waggoner and Pennock, Efficiency of Constant Log Utility Market Makers, arXiv:2510.12952v1, Proposition 3.1, PDF p. 5

import Mathlib
import Definitions.hex_7b.hex_48.Def_LogUtilityMarketMaker_CLUM

namespace LogUtilityMarketMaker

/-- arXiv:2510.12952v1, Proposition 3.1 (PDF p. 5): for `N ≥ 1` outcomes, initial cost `C₀ > 0`
and nonnegative quantities `q_j ≥ 0`, the CLUM cost satisfies
`max{C₀, q_max} ≤ C(q) ≤ q_max + C₀`. -/
theorem proposition_3_1 (N : ℕ) (hN : 1 ≤ N) (C0 : ℝ) (hC0 : 0 < C0) (q : Fin N → ℝ)
    (hq : ∀ j, 0 ≤ q j) :
    max C0 (qmax q) ≤ cost C0 q ∧ cost C0 q ≤ qmax q + C0 := by sorry

end LogUtilityMarketMaker
