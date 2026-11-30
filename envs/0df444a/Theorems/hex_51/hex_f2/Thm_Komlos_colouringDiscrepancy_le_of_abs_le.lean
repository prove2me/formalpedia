-- Prove2me | Theorems.hex_51.hex_f2.Thm_Komlos_colouringDiscrepancy_le_of_abs_le
-- name    : Komlos.colouringDiscrepancy_le_of_abs_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T09:57:07.225859+00:00
-- url     : https://prove2.me/theorems/51f2831f-682c-4791-857d-0b229c2fb60f
-- title:
--   Komlos: colouring Discrepancy le of abs le
-- statement:
--   A matrix whose entries are at most `c` in absolute value has colouring discrepancy at most
--   `c` times its number of columns.
--
--   Source: https://github.com/gdahia/komlos/blob/d802857449234318d557361b1dbb0a27e0258528/Komlos/Discrepancy.lean#L73-L82
-- source:
--   https://github.com/gdahia/komlos/blob/d802857449234318d557361b1dbb0a27e0258528/Komlos/Discrepancy.lean#L73-L82

module
public import Mathlib
public import Definitions.hex_fe.hex_4c.Def_Komlos_Discrepancy
set_option autoImplicit true
@[expose] public section
public section
open Komlos
open Finset Matrix
variable {m n : Type*}
variable [Fintype m] [Fintype n]

theorem Komlos.colouringDiscrepancy_le_of_abs_le {A : Matrix m n ℝ} {χ : n → ℝ} (hχ : IsColouring χ)
    {c : ℝ} (hc : 0 ≤ c) (hA : ∀ i j, |A i j| ≤ c) :
    colouringDiscrepancy A χ ≤ Fintype.card n * c := by sorry
