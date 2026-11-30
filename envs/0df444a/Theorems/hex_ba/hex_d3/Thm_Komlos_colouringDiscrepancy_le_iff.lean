-- Prove2me | Theorems.hex_ba.hex_d3.Thm_Komlos_colouringDiscrepancy_le_iff
-- name    : Komlos.colouringDiscrepancy_le_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T09:36:47.031945+00:00
-- url     : https://prove2.me/theorems/bad3bc51-69ac-5bff-9ee4-48ae9b82750c
-- title:
--   Komlos: colouring Discrepancy le iff
-- statement:
--   The Komlos construction uses the colouring Discrepancy le iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/gdahia/komlos/blob/d802857449234318d557361b1dbb0a27e0258528/Komlos/Discrepancy.lean#L59-L62
-- source:
--   https://github.com/gdahia/komlos/blob/d802857449234318d557361b1dbb0a27e0258528/Komlos/Discrepancy.lean#L59-L62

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

theorem Komlos.colouringDiscrepancy_le_iff {A : Matrix m n ℝ} {χ : n → ℝ} {C : ℝ} (hC : 0 ≤ C) :
    colouringDiscrepancy A χ ≤ C ↔ ∀ i, |∑ j, A i j * χ j| ≤ C := by sorry
