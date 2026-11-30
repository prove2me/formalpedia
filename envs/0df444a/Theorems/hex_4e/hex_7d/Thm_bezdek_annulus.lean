-- Prove2me | Theorems.hex_4e.hex_7d.Thm_bezdek_annulus
-- name    : bezdek_annulus
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:27:33.247671+00:00
-- url     : https://prove2.me/theorems/4e7d3b46-5e0f-5394-a8a2-6dba2a8e3097
-- title:
--   bezdek annulus: bezdek annulus
-- statement:
--   Bezdek's annulus theorem in the comparator form.
--
--   Source: https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/Solution.lean#L65-L80
-- source:
--   https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/Solution.lean#L65-L80

module
public import Mathlib
public import Definitions.hex_11.hex_2c.Def_PlanksLean_Overlap_Main
public import Definitions.hex_75.hex_e2.Def_PlanksLean_Solution
public import Theorems.hex_a2.hex_15.Thm_Annulus_bezdek_annulus

set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators InnerProductSpace

theorem bezdek_annulus :
    ∃ r : ℝ,
      0 < r ∧
      ∀ {n : ℕ}
        (u : Fin n → Plane)
        (a w : Fin n → ℝ),
        (∀ i, ‖u i‖ = 1) →
        (∀ i, 0 ≤ w i) →
        (∀ x : Plane,
          r ≤ ‖x‖ →
          ‖x‖ ≤ 1 →
          ∃ i,
            |⟪x, u i⟫_ℝ - a i| ≤ w i / 2) →
        2 ≤ ∑ i, w i := by sorry
