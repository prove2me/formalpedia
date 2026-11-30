-- Prove2me | Theorems.hex_87.hex_fb.Thm_Komlos_colouringDiscrepancy_add_le
-- name    : Komlos.colouringDiscrepancy_add_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T09:52:31.184169+00:00
-- url     : https://prove2.me/theorems/87fb8a78-6f44-4f4e-9f5b-778db4c4d795
-- title:
--   Komlos: colouring Discrepancy add le
-- statement:
--   The Komlos construction uses the colouring Discrepancy add le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/gdahia/komlos/blob/d802857449234318d557361b1dbb0a27e0258528/Komlos/Discrepancy.lean#L67-L69
-- source:
--   https://github.com/gdahia/komlos/blob/d802857449234318d557361b1dbb0a27e0258528/Komlos/Discrepancy.lean#L67-L69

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

theorem Komlos.colouringDiscrepancy_add_le (A B : Matrix m n ℝ) (χ : n → ℝ) :
    colouringDiscrepancy (A + B) χ ≤ colouringDiscrepancy A χ + colouringDiscrepancy B χ := by sorry
