-- Prove2me | Theorems.hex_64.hex_41.Thm_AutobidInapprox_poa_two_minus_inv_cap
-- name    : AutobidInapprox.poa_two_minus_inv_cap
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T07:19:01.45835+00:00
-- url     : https://prove2.me/theorems/64418f70-8643-50ee-8574-e07dc55d5df3
-- title:
--   Price of anarchy at most $2-1/M$ under multiplier cap $M$
-- statement:
--   Let $I$ be an instance with at least one autobidder, nonnegative values $v_{ij}\ge0$, no reserve prices, and multiplier cap $M$ (so every multiplier lies in $[1,M]$). Every autobidding equilibrium $(m,x)$ in the sense of Definition 2.1 satisfies
--
--   $$
--   M\cdot\sup_{x^*}\mathrm{Wel}(x^*)\;\le\;(2M-1)\cdot\mathrm{Wel}(x),
--   \qquad\text{that is,}\qquad
--   \frac{\sup_{x^*}\mathrm{Wel}(x^*)}{\mathrm{Wel}(x)}\le 2-\frac1M\quad\text{whenever }\mathrm{Wel}(x)>0 .
--   $$
--
--   This is a cap-dependent sharpening of Proposition 2.6: the price of anarchy (2) of autobidding equilibria is at most $2-1/M$, which is strictly below $2$ for every finite cap and equals $1$ when $M=1$. It also improves on the bound $\mathrm{OPT}\le M\cdot\mathrm{Wel}(x)$ for every $M>1$, since $2-1/M<M$ exactly when $(M-1)^2>0$.
--
--   **Formalization Note** The statement is written in multiplied-out form, so it also holds (trivially informative) when $\mathrm{Wel}(x)=0$. The optimum $\sup_{x^*}\mathrm{Wel}(x^*)$ is `I.optAllocWelfare`, the supremum over all feasible fractional allocations.
-- source:
--   arXiv:2602.09110v1 (Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria), Definition 2.1 (p. 8), price of anarchy (2) and Proposition 2.6 (p. 9), proof in Section A.1 (p. 26)

import Mathlib
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives

noncomputable section
open Classical

namespace AutobidInapprox

/-- **The price of anarchy with multiplier cap `M` is at most `2 − 1/M`** (a cap-dependent
sharpening of Proposition 2.6, arXiv:2602.09110v1, p. 9 and Section A.1, p. 26). On an instance with
nonnegative values, no reserve prices and at least one autobidder, every autobidding equilibrium
`(m, x)` satisfies `M · sup_{x*} Wel(x*) ≤ (2M − 1) · Wel(x)`, i.e. `OPT ≤ (2 − 1/M) · Wel(x)`. -/
theorem poa_two_minus_inv_cap {N S : Type} [Fintype N] [Fintype S] [Nonempty N]
    (I : Instance N S) (hv : ∀ i j, 0 ≤ I.val i j) (hNR : I.NoReserve) (m : N → ℝ)
    (x : N → S → ℝ) (heq : I.IsEquilibrium m x) :
    I.M * I.optAllocWelfare ≤ (2 * I.M - 1) * I.welfare x := by
  sorry

end AutobidInapprox
