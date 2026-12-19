-- Prove2me | Theorems.hex_a8.hex_6e.Thm_AutobidInapprox_proposition_2_6
-- name    : AutobidInapprox.proposition_2_6
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T16:15:38.409089+00:00
-- url     : https://prove2.me/theorems/a86e6a68-4e43-5a88-9d7a-4f9b092951fd
-- title:
--   Proposition 2.6: the price of anarchy of autobidding equilibria is at most $2$
-- statement:
--   **Proposition 2.6** (Aggarwal et al., 2019). The price of anarchy of autobidding equilibria is at most $2$.
--
--   Consider an autobidding instance with a nonempty finite set of autobidders, a finite set of items, nonnegative values $v_{ij}\ge 0$, and no reserve prices or signals. Let $(\boldsymbol m,\boldsymbol x)$ be an autobidding equilibrium (Definition 2.1). Then its liquid welfare is at least half of the optimal welfare:
--   $$\sup_{\boldsymbol x^*}\mathrm{LWel}(\boldsymbol x^*)\ \le\ 2\,\mathrm{LWel}(\boldsymbol x),$$
--   where the supremum ranges over all allocations $\boldsymbol x^*\in[0,1]^{n\times k}$ that fully allocate every item, and $\mathrm{LWel}(\boldsymbol x)=\sum_i\sum_j x_{ij}v_{ij}$ (budgets are infinite and RoS targets equal $1$).
--
--   By this proposition, $\rho=2$ is achieved by any autobidding equilibrium. The interesting regime for the approximation problem (3) is therefore $\rho<2$, and Theorems 3.14 and 3.19 show that it is NP-hard to approach this bound.
-- source:
--   Anagnostides, Gemp, Piliouras, Spendlove, arXiv:2602.09110v1, Proposition 2.6 (p. 9), proof in Section A.1 (p. 26); originally Aggarwal, Badanidiyuru, Mehta 2019

import Mathlib
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives

noncomputable section
open Classical

namespace AutobidInapprox

/-- **Proposition 2.6** (Aggarwal et al. 2019; arXiv:2602.09110v1, p. 9, proof in Section A.1,
p. 26). The price of anarchy of autobidding equilibria is at most `2`: on an instance with
nonnegative values, no reserve prices or signals, and at least one autobidder, every autobidding
equilibrium `(m, x)` has welfare at least half the optimal welfare,
`sup_{x*} LWel(x*) ≤ 2 LWel(x)`. -/
theorem proposition_2_6 {N S : Type} [Fintype N] [Fintype S] [Nonempty N] (I : Instance N S)
    (hv : ∀ i j, 0 ≤ I.val i j) (hNR : I.NoReserve) (m : N → ℝ) (x : N → S → ℝ)
    (heq : I.IsEquilibrium m x) :
    I.optAllocWelfare ≤ 2 * I.welfare x := by
  sorry

end AutobidInapprox
