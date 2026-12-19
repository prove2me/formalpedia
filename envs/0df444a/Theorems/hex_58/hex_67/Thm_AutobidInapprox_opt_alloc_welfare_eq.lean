-- Prove2me | Theorems.hex_58.hex_67.Thm_AutobidInapprox_opt_alloc_welfare_eq
-- name    : AutobidInapprox.opt_alloc_welfare_eq
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T07:10:45.134391+00:00
-- url     : https://prove2.me/theorems/58677658-acac-55ab-801b-3338bd0c686c
-- title:
--   Optimal welfare is the sum of top values: $\sup_{x^*}\mathrm{Wel}(x^*)=\sum_j\max_i v_{ij}$
-- statement:
--   Let $I$ be an instance with at least one autobidder, values $v_{ij}$, and items $j\in S$. The optimal welfare benchmark of Section 2 is the supremum of the welfare over all fractional allocations,
--
--   $$
--   \mathrm{OPT}=\sup_{x^*}\mathrm{Wel}(x^*),\qquad \mathrm{Wel}(x)=\sum_i\sum_jx_{ij}v_{ij},
--   $$
--
--   where an allocation has $x_{ij}\in[0,1]$ and $\sum_ix_{ij}=1$ for every item. This supremum is a maximum, and it equals the sum of the top values:
--
--   $$
--   \mathrm{OPT}=\sum_{j\in S}\max_iv_{ij}.
--   $$
--
--   It is attained by giving each item entirely to an autobidder that values it most.
--
--   With budgets $B_i=+\infty$ and RoS targets $\tau_i=1$, the liquid welfare $\mathrm{LWel}$ coincides with $\mathrm{Wel}$, so this is the benchmark $\sup_{x^*}\mathrm{LWel}(x^*)$ used throughout the paper, for example in Proposition 2.6 and Corollary 3.15. The closed form makes the benchmark trivial to compute. The hardness results of the paper therefore concern finding good *equilibria* (or sequences), not evaluating the benchmark.
-- source:
--   arXiv:2602.09110v1 (Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria), Section 2 (p. 7: liquid welfare with B_i = +infinity, tau_i = 1, and the benchmark sup_{x*} LWel(x*) of (2)-(3), p. 9)

import Mathlib
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives

noncomputable section
open Classical

namespace AutobidInapprox

/-- **The optimal welfare is the sum of the top values** (arXiv:2602.09110v1, Section 2, p. 7: the
benchmark `sup_{x*} LWel(x*)` with budgets `B_i = +∞` and targets `τ_i = 1`). On any instance with at
least one autobidder, the supremum of the welfare over all allocations is attained by giving every
item to an autobidder that values it most:
`sup_{x*} Wel(x*) = Σ_j max_i v_{ij}`. -/
theorem opt_alloc_welfare_eq {N S : Type} [Fintype N] [Fintype S] [Nonempty N]
    (I : Instance N S) :
    I.optAllocWelfare = ∑ j, Finset.univ.sup' Finset.univ_nonempty (fun i => I.val i j) := by
  sorry

end AutobidInapprox
