-- Prove2me | Theorems.hex_d8.hex_d6.Thm_AutobidInapprox_gap_forces_high_revenue
-- name    : AutobidInapprox.gap_forces_high_revenue
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T09:09:20.401823+00:00
-- url     : https://prove2.me/theorems/d8d64248-32c1-5547-99b5-43acae2f51f2
-- title:
--   Equilibria with welfare gap $2-\varepsilon$ have revenue at least $(1-\varepsilon)$ times welfare
-- statement:
--   Let $I$ be an instance with nonnegative values, no reserve prices, and at least one autobidder. Let $(m,x)$ be an autobidding equilibrium (Definition 2.1) that is no better than a $(2-\varepsilon)$-approximation of the optimal welfare:
--
--   $$
--   (2-\varepsilon)\,\mathrm{Wel}(x)\;\le\;\sup_{x^*}\mathrm{Wel}(x^*).
--   $$
--
--   Then its revenue is almost all of its welfare:
--
--   $$
--   (1-\varepsilon)\,\mathrm{Wel}(x)\;\le\;\mathrm{Rev}(m,x)\;\le\;\mathrm{Wel}(x).
--   $$
--
--   The paper studies two objectives for equilibrium selection, liquid welfare and revenue (Section 2, and Theorems 3.10 and 3.14). This statement shows that near-worst equilibria in the welfare sense are near-best in the sense of revenue extraction: the autobidders' RoS constraints are almost tight in aggregate. The upper bound $\mathrm{Rev}\le\mathrm{Wel}$ is the RoS constraint summed over autobidders.
-- source:
--   arXiv:2602.09110v1 (Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria), Proposition 2.6 (p. 9) and the chain in its proof (Section A.1, p. 26); objectives (3) (p. 9), Theorem 3.10 (p. 15), Theorem 3.14 (p. 17)

import Mathlib
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives

noncomputable section
open Classical

namespace AutobidInapprox

/-- **Equilibria with a welfare gap extract almost all their welfare as revenue** (the chain in the
proof of Proposition 2.6, arXiv:2602.09110v1, Section A.1, p. 26, compared with the welfare and
revenue objectives of Section 2, p. 9, and Theorems 3.10 and 3.14, pp. 15-17). On an instance with
nonnegative values, no reserve prices and at least one autobidder, if an autobidding equilibrium
`(m, x)` satisfies `(2 − ε) · Wel(x) ≤ sup_{x*} Wel(x*)`, then
`(1 − ε) · Wel(x) ≤ Rev(m, x) ≤ Wel(x)`. -/
theorem gap_forces_high_revenue {N S : Type} [Fintype N] [Fintype S] [Nonempty N]
    (I : Instance N S) (hv : ∀ i j, 0 ≤ I.val i j) (hNR : I.NoReserve) (m : N → ℝ)
    (x : N → S → ℝ) (heq : I.IsEquilibrium m x) (ε : ℝ)
    (hgap : (2 - ε) * I.welfare x ≤ I.optAllocWelfare) :
    (1 - ε) * I.welfare x ≤ I.revenue m x ∧ I.revenue m x ≤ I.welfare x := by
  sorry

end AutobidInapprox
