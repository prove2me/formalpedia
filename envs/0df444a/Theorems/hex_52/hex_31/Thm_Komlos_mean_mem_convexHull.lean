-- Prove2me | Theorems.hex_52.hex_31.Thm_Komlos_mean_mem_convexHull
-- name    : Komlos.mean_mem_convexHull
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T10:06:16.539658+00:00
-- url     : https://prove2.me/theorems/52312cd7-ed3e-4f86-bd91-9635238a7acf
-- title:
--   Komlos: mean mem convex Hull
-- statement:
--   The Komlos construction uses the mean mem convex Hull property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/gdahia/komlos/blob/d802857449234318d557361b1dbb0a27e0258528/Komlos/Distribution.lean#L105-L110
-- source:
--   https://github.com/gdahia/komlos/blob/d802857449234318d557361b1dbb0a27e0258528/Komlos/Distribution.lean#L105-L110

module
public import Mathlib
public import Definitions.hex_a6.hex_4b.Def_Komlos_Distribution
set_option autoImplicit true
@[expose] public section
public section
open Komlos
open Finsupp Finset
variable {E : Type*}

theorem Komlos.mean_mem_convexHull [AddCommGroup E] [Module ℝ E] {S : E →₀ ℝ} (hS : IsDist S)
    {s : Finset E} (h : S.support ⊆ s) : mean S ∈ convexHull ℝ (s : Set E) := by sorry
