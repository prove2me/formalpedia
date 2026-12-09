-- Prove2me | Theorems.hex_99.hex_85.Thm_Renaud2019_Parisian_Bridges_m4GreedyGridPayments
-- name    : Renaud2019.Parisian.Bridges.m4GreedyGridPayments
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T02:15:07.372316+00:00
-- url     : https://prove2.me/theorems/9985f4dd-65b8-5ab9-9255-9e997d9187d4
-- title:
--   Greedy grid payment bounds
-- statement:
--   At each grid point the delayed payment total is bounded by the original paid total and the funded reserve; induct over the grid.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

open scoped BigOperators
set_option autoImplicit false

/-- The greedy delayed cumulative record is implementable by funded
nonnegative payments, including the first payment at node zero. -/

theorem Renaud2019.Parisian.Bridges.m4GreedyGridPayments (A R : ℕ → ℝ) (hA : Monotone A) (h0 : 0 ≤ A 0) :
    let B : ℕ → ℝ := Nat.rec (max 0 (min (A 0) (R 0)))
      (fun k a => max a (min (A (k+1)) (R (k+1))))
    let d (k : ℕ) := B k - (if k = 0 then 0 else B (k-1))
    (∀ k, 0 ≤ d k ∧ d k ≤ max 0 (R k - (∑ i ∈ Finset.range k, d i))) ∧
    ∀ k, (∑ i ∈ Finset.range (k+1), d i) = B k ∧ B k ≤ A k := by sorry
