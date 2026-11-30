-- Prove2me | Theorems.hex_b3.hex_e4.Thm_Komlos_add_smul_mem_convexHull
-- name    : Komlos.add_smul_mem_convexHull
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T11:02:06.303185+00:00
-- url     : https://prove2.me/theorems/b3e4f637-cd37-4951-acc1-14f621a78df4
-- title:
--   Komlos: add smul mem convex Hull
-- statement:
--   A point of the segment between `x - v` and `x + v` lies in the convex hull of any set
--   containing both endpoints.
--
--   Source: https://github.com/gdahia/komlos/blob/d802857449234318d557361b1dbb0a27e0258528/Komlos/Pullback.lean#L45-L50
-- source:
--   https://github.com/gdahia/komlos/blob/d802857449234318d557361b1dbb0a27e0258528/Komlos/Pullback.lean#L45-L50

module
public import Definitions.hex_e4.hex_f5.Def_Komlos_Split
public import Definitions.hex_d5.hex_32.Def_Komlos_Pullback
set_option autoImplicit true
@[expose] public section
public section
open Komlos
open Finsupp Finset
variable {E : Type*} [AddCommGroup E] [Module ℝ E]

theorem Komlos.add_smul_mem_convexHull {s : Set E} {x v : E} (h₁ : x - v ∈ s) (h₂ : x + v ∈ s) {c : ℝ}
    (hc : |c| ≤ 1) : x + c • v ∈ convexHull ℝ s := by sorry
