-- Prove2me | Theorems.hex_75.hex_35.Thm_FractionalTorusHeatTrace_summable_exp_neg_mul_norm_sq_lattice
-- name    : FractionalTorusHeatTrace.summable_exp_neg_mul_norm_sq_lattice
-- status  : Proved
-- author  : @Shiv__0
-- created : 2026-12-01T09:59:13.864732+00:00
-- url     : https://prove2.me/theorems/7535fc54-a360-59c0-b835-e6096bbce75a
-- title:
--   Gaussian Summability Over Full-Rank Euclidean Lattices
-- statement:
--   Let $d \ge 1$ be an integer and let $L \subset \mathbb{R}^d$ be a full-rank $\mathbb{Z}$-lattice equipped with the discrete subspace topology. For any positive real parameter $c > 0$, prove that the Gaussian lattice series
--   $$\sum_{v \in L} \exp\!\left(-c \|v\|^2\right)$$
--   is summable over $L$ (in the unconditional $\mathbb{R}$-valued sense of Mathlib's `Summable`).
-- source:
--   Decomposition lemma 2A for Milestone 2 (classical theta Poisson identity) of FractionalTorusHeatTrace.

import Definitions.hex_af.hex_2d.Def_FractionalTorusHeatTrace_Lattice

set_option autoImplicit false

namespace FractionalTorusHeatTrace

theorem summable_exp_neg_mul_norm_sq_lattice
    (d : ℕ) (hd : 1 ≤ d)
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin d)))
    [DiscreteTopology L] [IsZLattice ℝ L]
    (c : ℝ) (hc : 0 < c) :
    Summable (fun v : L =>
      Real.exp (-c * ‖(v : EuclideanSpace ℝ (Fin d))‖ ^ 2)) := by sorry

end FractionalTorusHeatTrace
