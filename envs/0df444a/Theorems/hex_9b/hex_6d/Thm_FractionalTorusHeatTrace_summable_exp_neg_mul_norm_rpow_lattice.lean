-- Prove2me | Theorems.hex_9b.hex_6d.Thm_FractionalTorusHeatTrace_summable_exp_neg_mul_norm_rpow_lattice
-- name    : FractionalTorusHeatTrace.summable_exp_neg_mul_norm_rpow_lattice
-- status  : Proved
-- author  : @Shiv__0
-- created : 2026-12-02T15:57:35.651981+00:00
-- url     : https://prove2.me/theorems/9b6d591b-63a2-5cd2-bec2-cd623daeb5f0
-- title:
--   Stretched-exponential lattice summability $\sum_{v \in L} e^{-c \|v\|^\alpha}$
-- statement:
--   Let $d \ge 1$, let $L \subset \mathbb{R}^d$ be a discrete full-rank $\mathbb{Z}$-lattice, and let $\alpha > 0$ and $c > 0$. Then the stretched-exponential series over the lattice converges unconditionally:
--
--   $$\sum_{v \in L} e^{-c \|v\|^\alpha} < \infty.$$
--
--   This generalizes Gaussian lattice summability ($\alpha = 2$) to arbitrary positive exponents $\alpha > 0$, providing the convergence estimate used in Bochner subordination of the fractional heat trace and Mittag--Leffler / Weyl asymptotics.
--
--   **Formalization Note** The ambient space is `EuclideanSpace ℝ (Fin d)` with `[DiscreteTopology L]` and `[IsZLattice ℝ L]`.
-- source:
--   Bochner 1949 (doi:10.1073/pnas.35.7.368); Roncal-Stinga 2016 (arXiv:1209.6104)

import Definitions.hex_af.hex_2d.Def_FractionalTorusHeatTrace_Lattice

set_option autoImplicit false

namespace FractionalTorusHeatTrace

theorem summable_exp_neg_mul_norm_rpow_lattice
    (d : ℕ) (hd : 1 ≤ d)
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin d)))
    [DiscreteTopology L] [IsZLattice ℝ L]
    (α c : ℝ) (hα : 0 < α) (hc : 0 < c) :
    Summable (fun v : L =>
      Real.exp (-c * ‖(v : EuclideanSpace ℝ (Fin d))‖ ^ α)) := by sorry

end FractionalTorusHeatTrace
