-- Prove2me | Theorems.hex_d3.hex_be.Thm_Komlos_exists_int_approx
-- name    : Komlos.exists_int_approx
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T10:30:56.15144+00:00
-- url     : https://prove2.me/theorems/d3be52a5-3cd4-4bb7-b18d-b09d43dec587
-- title:
--   Komlos: exists int approx
-- statement:
--   Truncation toward zero on the grid `N⁻¹ • ℤ`.
--
--   Source: https://github.com/gdahia/komlos/blob/d802857449234318d557361b1dbb0a27e0258528/Komlos/Approximation.lean#L25-L39
-- source:
--   https://github.com/gdahia/komlos/blob/d802857449234318d557361b1dbb0a27e0258528/Komlos/Approximation.lean#L25-L39

module
public import Mathlib
public import Definitions.hex_a4.hex_4c.Def_Komlos_Approximation
set_option autoImplicit true
@[expose] public section
public section
open Komlos
open Finset

theorem Komlos.exists_int_approx (x : ℝ) {N : ℕ} (hN : 0 < N) :
    ∃ m : ℤ, |(m : ℝ) / N| ≤ |x| ∧ |x - (m : ℝ) / N| ≤ 1 / N := by sorry
