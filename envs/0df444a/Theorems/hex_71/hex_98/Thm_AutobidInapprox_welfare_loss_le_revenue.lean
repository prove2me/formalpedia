-- Prove2me | Theorems.hex_71.hex_98.Thm_AutobidInapprox_welfare_loss_le_revenue
-- name    : AutobidInapprox.welfare_loss_le_revenue
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T06:59:00.113678+00:00
-- url     : https://prove2.me/theorems/71989c8d-6e39-58ab-a134-89460eb71e27
-- title:
--   Welfare loss is at most revenue: $\mathrm{OPT}-\mathrm{Wel}(x)\le\mathrm{Rev}(m,x)\le\mathrm{Wel}(x)$
-- statement:
--   Let $I$ be an instance with nonnegative values and no reserve prices, and let $(m,x)$ be an autobidding equilibrium (Definition 2.1). Write $\mathrm{OPT}=\sup_{x^*}\mathrm{Wel}(x^*)$ for the optimal welfare and $\mathrm{Rev}(m,x)=\sum_i\sum_jx_{ij}p_{ij}$ for the revenue. Then
--
--   $$
--   \mathrm{OPT}-\mathrm{Wel}(x)\;\le\;\mathrm{Rev}(m,x)\;\le\;\mathrm{Wel}(x).
--   $$
--
--   In words, the welfare an equilibrium loses compared with the optimum is at most the revenue it raises, and that revenue is at most its welfare. This is the chain of inequalities in the proof of Proposition 2.6 (Section A.1):
--
--   $$
--   \mathrm{LWel}(x)-\mathrm{OPT}\ge-\sum_{j\in S'}v_{i^*j}\ge-\sum_{j\in S'}p_j\ge-\sum_{i}\sum_{j}x_{ij}p_j\ge-\mathrm{LWel}(x),
--   $$
--
--   stated with its intermediate quantity, the revenue, made explicit. The price-of-anarchy bound $\mathrm{OPT}\le2\,\mathrm{Wel}(x)$ follows by combining the two inequalities. The first inequality also shows that an equilibrium with small revenue is nearly optimal.
-- source:
--   arXiv:2602.09110v1 (Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria), proof of Proposition 2.6, Section A.1 (p. 26), displayed chain of inequalities

import Mathlib
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives

noncomputable section
open Classical

namespace AutobidInapprox

/-- **The welfare loss of an equilibrium is paid for by its revenue** (the displayed chain in the
proof of Proposition 2.6, arXiv:2602.09110v1, Section A.1, p. 26:
`LWel(x) − OPT ≥ −Σ_{j∈S'} v_{i*j} ≥ −Σ_{j∈S'} p_j ≥ −Σ_i Σ_j x_{ij} p_j ≥ −LWel(x)`). On an instance
with nonnegative values and no reserve prices, every autobidding equilibrium `(m, x)` satisfies
`sup_{x*} Wel(x*) − Wel(x) ≤ Rev(m, x) ≤ Wel(x)`. -/
theorem welfare_loss_le_revenue {N S : Type} [Fintype N] [Fintype S] [Nonempty N]
    (I : Instance N S) (hv : ∀ i j, 0 ≤ I.val i j) (hNR : I.NoReserve) (m : N → ℝ)
    (x : N → S → ℝ) (heq : I.IsEquilibrium m x) :
    I.optAllocWelfare - I.welfare x ≤ I.revenue m x ∧ I.revenue m x ≤ I.welfare x := by
  sorry

end AutobidInapprox
