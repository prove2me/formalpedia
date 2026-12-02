-- Prove2me | Theorems.hex_84.hex_91.Thm_Besicovitch_Example_le_prod_mul_add_sum_of_recursive
-- name    : Besicovitch.Example.le_prod_mul_add_sum_of_recursive
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:03:36.51309+00:00
-- url     : https://prove2.me/theorems/849168ad-c14d-5106-aefb-21bf2082ffca
-- title:
--   Example: le prod mul add sum of recursive
-- statement:
--   Unrolling the recursion from level `N` to level `n`.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Example/Recursion.lean#L30-L50
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Example/Recursion.lean#L30-L50

module
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.SumOverResidueClass
public import Definitions.hex_eb.hex_07.Def_Besicovitch_Example_Recursion
set_option autoImplicit false
@[expose] public section
public section
open Filter Finset Topology
open Besicovitch Besicovitch.Example
variable {u a e : ℕ → ℝ}

theorem Besicovitch.Example.le_prod_mul_add_sum_of_recursive (hu : ∀ n, 0 ≤ u n) (ha : ∀ n, 0 ≤ a n)
    (ha1 : ∀ n, a n ≤ 1) (he : ∀ n, 0 ≤ e n)
    (h : ∀ n, u (n + 1) ≤ (1 - a (n + 1)) * u n + e (n + 1)) (N : ℕ) :
    ∀ n, N ≤ n →
      u n ≤ (∏ k ∈ Ioc N n, (1 - a k)) * u N + ∑ k ∈ Ioc N n, e k := by sorry
