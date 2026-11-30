-- Prove2me | Theorems.hex_89.hex_40.Thm_Komlos_exists_isColouring_colouringDiscrepancy_eq
-- name    : Komlos.exists_isColouring_colouringDiscrepancy_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T09:58:14.292927+00:00
-- url     : https://prove2.me/theorems/89401dcd-3040-4124-b48e-653698bde2f2
-- title:
--   Komlos: exists is Colouring colouring Discrepancy eq
-- statement:
--   The Komlos construction uses the exists is Colouring colouring Discrepancy eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/gdahia/komlos/blob/d802857449234318d557361b1dbb0a27e0258528/Komlos/Discrepancy.lean#L96-L100
-- source:
--   https://github.com/gdahia/komlos/blob/d802857449234318d557361b1dbb0a27e0258528/Komlos/Discrepancy.lean#L96-L100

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

theorem Komlos.exists_isColouring_colouringDiscrepancy_eq (A : Matrix m n ℝ) :
    ∃ χ, IsColouring χ ∧ colouringDiscrepancy A χ = discrepancy A := by sorry
