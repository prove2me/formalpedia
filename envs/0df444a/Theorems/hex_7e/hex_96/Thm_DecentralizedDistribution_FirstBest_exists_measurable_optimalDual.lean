-- Prove2me | Theorems.hex_7e.hex_96.Thm_DecentralizedDistribution_FirstBest_exists_measurable_optimalDual
-- name    : DecentralizedDistribution.FirstBest.exists_measurable_optimalDual
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T15:32:20.897627+00:00
-- url     : https://prove2.me/theorems/7e9656ea-5a68-53bd-836b-a38763f875e3
-- title:
--   Measurable selection of optimal dual prices of the shipping LP (6)
-- statement:
--   Let $[Z]=(\vec Z_1,\dots,\vec Z_N)$ be a nonnegative inventory profile (all local stocks $X_n\ge0$ and all claims $Y_{w,n}\ge0$). For a demand realization $\vec D$, consider the dual of the grand-coalition shipping problem (6) in the variables $(\nu,\gamma,\delta)\in\mathbb R^N\times\mathbb R^W\times\mathbb R^N$:
--
--   $$\min\ \sum_{j}\nu_jH_j(\vec D)+\sum_w\gamma_w\sum_nY_{w,n}+\sum_n\delta_nE_n(\vec D)$$
--
--   subject to $\nu,\gamma,\delta\ge0$, $\beta_{j,n}\nu_j+\delta_n\ge\beta_{j,n}(r_n-v_j-t_{j,n})$ for every retailer $j$, and $\beta_{w,n}\gamma_w+\delta_n\ge\beta_{w,n}(r_n-v_w-t_{w,n})$ for every warehouse $w$. Here $H_j=\max\{X_j-D_j,0\}$ and $E_n=\max\{D_n-X_n,0\}$.
--
--   **Theorem.** There is a Borel measurable map $\vec D\mapsto(\nu,\gamma,\delta)(\vec D)$ such that, for every $\vec D\in\mathbb R^N$, $(\nu,\gamma,\delta)(\vec D)$ is an optimal solution of this dual.
--
--   This is the measurable tie-breaking rule that Corollary 5.1 and Theorem 5.1 of Anupindi–Bassok–Zemel (2001) take for granted ("an appropriate way of breaking ties", p. 361). It makes the side payments $w_n(\vec D)$, which are built from dual prices realization by realization, measurable functions of demand. In particular, the measurability hypothesis on the dual-price selection in Corollary 5.1 can always be met.
--
--   **Formalization Note** Optimality is `IsOptimalDual sys Z D p`: dual feasibility together with minimality of `dualObjective` over all dual-feasible prices. The paper does not write this dual out; it is the explicit form fixed in the mission's definitions.
-- source:
--   Anupindi, Bassok, Zemel (2001), A General Framework for the Study of Decentralized Distribution Systems, MSOM 3(4):349-368, https://doi.org/10.1287/msom.3.4.349.9973, p. 361 (tie-breaking of dual prices in Theorem 5.1 / Corollary 5.1; dual of Eq. (6))

import Mathlib
import Definitions.hex_23.hex_8c.Def_DecentralizedDistribution_FirstBest_System
import Definitions.hex_ff.hex_b9.Def_DecentralizedDistribution_FirstBest_DualPrices

namespace DecentralizedDistribution.FirstBest

theorem exists_measurable_optimalDual {N W : ℕ} (sys : System N W) (Z : Profile N W)
    (hZ : Z.Nonneg) :
    ∃ sel : Demand N → DualPrices N W, Measurable sel ∧ ∀ D, IsOptimalDual sys Z D (sel D) := by sorry

end DecentralizedDistribution.FirstBest
