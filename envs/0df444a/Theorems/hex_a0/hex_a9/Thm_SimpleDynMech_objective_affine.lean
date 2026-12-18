-- Prove2me | Theorems.hex_a0.hex_a9.Thm_SimpleDynMech_objective_affine
-- name    : SimpleDynMech.objective_affine
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T22:20:50.181654+00:00
-- url     : https://prove2.me/theorems/a0a9f7f8-78d9-5c53-af44-4e9c3fd5902b
-- title:
--   Sales and revenue are affine in each period’s allocation
-- statement:
--   Take finitely many monotone allocation profiles $r_i$ that agree outside a single period. Form a profile $r$ by replacing that period’s allocation by its weighted average, with weights summing to one. Sales and revenue satisfy
--   $$S(r)=\sum_i w_i S(r_i),\qquad R(r)=\sum_i w_i R(r_i).$$
--   This permits separate finite-dimensional optimization in each period.
-- source:
--   Correa, Cristi and Vargas Koch, https://arxiv.org/pdf/2410.11738v1, proof of Theorems 1 and 2, p. 17, separate linearity of the objective and inventory constraint.

import Definitions.hex_4c.hex_f6.Def_SimpleDynMech_AllocationTotals
open SimpleDynMech Set

theorem SimpleDynMech.objective_affine (m : Market) (s n : ℕ) (r : ℕ → ℝ → ℝ) (R : Fin n → ℕ → ℝ → ℝ)
    (w : Fin n → ℝ) (hs : ∑ i, w i = 1)
    (hR : ∀ i t, t < m.T → MonotoneOn (R i t) (Icc (0:ℝ) 1) ∧ MapsTo (R i t) (Icc (0:ℝ) 1) (Icc (0:ℝ) 1))
    (he : ∀ i j, j < m.T → j ≠ s → ∀ v ∈ Icc (0:ℝ) 1, R i j v = r j v)
    (hm : ∀ v ∈ Icc (0:ℝ) 1, r s v = ∑ i, w i * R i s v) :
    allocationSold m r = ∑ i, w i * allocationSold m (R i) ∧
    allocationRevenue m r = ∑ i, w i * allocationRevenue m (R i) := by sorry
