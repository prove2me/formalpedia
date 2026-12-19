-- Prove2me | Theorems.hex_71.hex_d7.Thm_AutobidInapprox_opt_le_welfare_add_revenue_reserves
-- name    : AutobidInapprox.opt_le_welfare_add_revenue_reserves
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T14:04:10.332109+00:00
-- url     : https://prove2.me/theorems/71d74404-701d-5a75-8603-91cd8f1b5018
-- title:
--   With reserves and signals: $\mathrm{OPT}\le\mathrm{Wel}+\mathrm{Rev}$ for full allocations
-- statement:
--   This result gives the revenue benchmark $\mathrm{OPT}\le\mathrm{Wel}+\mathrm{Rev}$ in the presence of reserve prices and signals, together with its price-of-anarchy consequence.
--
--   Consider an instance with nonnegative values, arbitrary item reserve prices and arbitrary bidder-specific signals (Remark 2.2, Definition 3.16). Let $m$ be any multipliers with $m_i\ge1$, and let $x$ be any allocation that sells every item fully. Then
--
--   $$
--   \mathrm{OPT}\le\mathrm{Wel}(x)+\mathrm{Rev}(x).
--   $$
--
--   If moreover $(m,x)$ is an autobidding equilibrium, then $\mathrm{OPT}\le2\,\mathrm{Wel}(x)$.
-- source:
--   arXiv:2602.09110v1 (Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria), Definition 2.1 (p. 8), Remark 2.2, Definition 3.16 (p. 17), and the accounting of Proposition 2.6 (p. 9) with its proof in Section A.1 (p. 26)

import Mathlib
import Definitions.hex_a1.hex_49.Def_AutobidInapprox_Model
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives

noncomputable section
open Classical

namespace AutobidInapprox

/-- **Optimal welfare is at most welfare plus revenue, with reserve prices and signals**
(Definition 2.1, p. 8, Remark 2.2 and Definition 3.16, p. 17, of arXiv:2602.09110v1, with the
accounting of Proposition 2.6, p. 9, and its proof in Section A.1, p. 26). On an instance with
nonnegative values and arbitrary item reserve prices and bidder signals, for any multipliers
`m_i ≥ 1` and any allocation `x` that sells every item fully,
`OPT ≤ Wel(x) + Rev(x)`. If moreover `(m, x)` is an autobidding equilibrium, then
`OPT ≤ 2 Wel(x)`. -/
theorem opt_le_welfare_add_revenue_reserves {N S : Type} [Fintype N] [Fintype S] [Nonempty N]
    (I : Instance N S) (hv : ∀ i j, 0 ≤ I.val i j) (m : N → ℝ) (hm : ∀ i, 1 ≤ m i)
    (x : N → S → ℝ) (hx : ∀ i j, 0 ≤ x i j) (hfull : ∀ j, ∑ i, x i j = 1) :
    I.optAllocWelfare ≤ I.welfare x + I.revenue m x ∧
      (I.IsEquilibrium m x → I.optAllocWelfare ≤ 2 * I.welfare x) := by
  sorry

end AutobidInapprox
