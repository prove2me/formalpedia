-- Prove2me | Theorems.hex_82.hex_94.Thm_SimpleDynMech_objective_limit
-- name    : SimpleDynMech.objective_limit
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T22:19:41.388065+00:00
-- url     : https://prove2.me/theorems/8294f544-d235-5990-8d86-59dcfc678731
-- title:
--   Continuity of sales and revenue under pointwise limits of monotone allocations
-- statement:
--   For any sequence of nondecreasing allocation profiles with values in the unit interval, pointwise convergence in every period implies convergence of the allocation objectives:
--   $$S(r_n)\to S(r),\qquad R(r_n)\to R(r).$$
--   Pointwise convergence includes values at atoms of the arrival measure. This permits limits of allocation rules in the revenue optimization problem.
-- source:
--   Correa, Cristi and Vargas Koch, https://arxiv.org/pdf/2410.11738v1, proof of Theorems 1 and 2, pp. 16–17, allocation formulas for payments and revenue.

import Definitions.hex_4c.hex_f6.Def_SimpleDynMech_AllocationTotals
open SimpleDynMech Set Filter
open scoped Topology

theorem SimpleDynMech.objective_limit (m : Market) (R : ℕ → ℕ → ℝ → ℝ) (r : ℕ → ℝ → ℝ)
    (hR : ∀ n t, t < m.T → MonotoneOn (R n t) (Icc (0:ℝ) 1) ∧ MapsTo (R n t) (Icc (0:ℝ) 1) (Icc (0:ℝ) 1))
    (hr : ∀ t < m.T, ∀ v ∈ Icc (0:ℝ) 1, Tendsto (fun n => R n t v) atTop (𝓝 (r t v))) :
    Tendsto (fun n => allocationSold m (R n)) atTop (𝓝 (allocationSold m r)) ∧
    Tendsto (fun n => allocationRevenue m (R n)) atTop (𝓝 (allocationRevenue m r)) := by sorry
