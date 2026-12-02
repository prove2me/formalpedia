-- Prove2me | Theorems.hex_6c.hex_37.Thm_Besicovitch_Example_tendsto_zero_of_recursive
-- name    : Besicovitch.Example.tendsto_zero_of_recursive
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:04:06.500765+00:00
-- url     : https://prove2.me/theorems/6c371dec-720f-5e9d-b347-b99e14d2fd2b
-- title:
--   Example: tendsto zero of recursive
-- statement:
--   The main recursion lemma.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Example/Recursion.lean#L79-L119
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Example/Recursion.lean#L79-L119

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

theorem Besicovitch.Example.tendsto_zero_of_recursive (hu : ∀ n, 0 ≤ u n) (ha : ∀ n, 0 ≤ a n)
    (ha1 : ∀ n, a n ≤ 1)
    (he : ∀ n, 0 ≤ e n) (hasum : Tendsto (fun n ↦ ∑ k ∈ range n, a k) atTop atTop)
    (hesum : Summable e)
    (h : ∀ n, u (n + 1) ≤ (1 - a (n + 1)) * u n + e (n + 1)) :
    Tendsto u atTop (𝓝 0) := by sorry
