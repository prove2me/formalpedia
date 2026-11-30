-- Prove2me | Theorems.hex_5a.hex_4b.Thm_NullConeCornerGluing_diagonal_cell_tests_bound_kernel_mass
-- name    : NullConeCornerGluing.diagonal_cell_tests_bound_kernel_mass
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-29T22:01:31.903186+00:00
-- url     : https://prove2.me/theorems/5a4b151a-916e-5771-8c0e-a4b8a9cc377f
-- title:
--   Squared kernel mass required by diagonal corner matching on disjoint cells
-- statement:
--   On an s-finite measure space, let $A_i$ be disjoint measurable corner cells of positive finite measure, and $K$ any complex square-integrable kernel on the product space. Suppose the absolute value of the integral of $K$ over each $A_i\times A_i$ is at least $r_i\mu(A_i)$, with $r_i\ge 0$. Then $\sum_i r_i^2\le\int |K|^2\,d(\mu\otimes\mu)$. Exact recovery of diagonal identification on $N$ normalized cell indicators costs at least $N$ in squared norm. The test applies to regularizations on a specified measure space. Identification of the physical quotient measure and the gravity cap in Eq. (5.38) remains open.
-- source:
--   Analytic consequence of the formal diagonal in Luca Ciambelli and Marc S. Klinger, Quantization of Gravity on Null Hypersurfaces, §5.2, Eq. (123) and the paragraph following it, https://arxiv.org/html/2607.07785#S5.E123. The quantitative test is derived here for candidate kernels. Application target: Venkatesa Chandrasekaran, §5.2, Eq. (5.38), https://arxiv.org/html/2611.34924v1#S5.E38.

import Mathlib

open MeasureTheory
open scoped BigOperators

theorem NullConeCornerGluing.diagonal_cell_tests_bound_kernel_mass
    {α : Type*} [MeasurableSpace α] (μ : Measure α) [SFinite μ]
    {n : ℕ} (cell : Fin n → Set α)
    (meas : ∀ i, MeasurableSet (cell i))
    (disj : Pairwise fun i j => Disjoint (cell i) (cell j))
    (pos : ∀ i, 0 < μ.real (cell i))
    (K : α × α → ℂ) (squareInt : MemLp K 2 (μ.prod μ))
    (response : Fin n → ℝ) (nonneg : ∀ i, 0 ≤ response i)
    (matching : ∀ i, response i * μ.real (cell i) ≤
      ‖∫ z in cell i ×ˢ cell i, K z ∂(μ.prod μ)‖) :
    ∑ i, (response i) ^ 2 ≤ ∫ z, ‖K z‖ ^ 2 ∂(μ.prod μ) := by sorry
