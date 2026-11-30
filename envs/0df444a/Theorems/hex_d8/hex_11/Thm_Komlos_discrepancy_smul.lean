-- Prove2me | Theorems.hex_d8.hex_11.Thm_Komlos_discrepancy_smul
-- name    : Komlos.discrepancy_smul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T09:57:57.018692+00:00
-- url     : https://prove2.me/theorems/d811c242-540e-59e9-964b-26cd8540e319
-- title:
--   Komlos: discrepancy smul
-- statement:
--   The Komlos construction uses the discrepancy smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/gdahia/komlos/blob/d802857449234318d557361b1dbb0a27e0258528/Komlos/Discrepancy.lean#L88-L89
-- source:
--   https://github.com/gdahia/komlos/blob/d802857449234318d557361b1dbb0a27e0258528/Komlos/Discrepancy.lean#L88-L89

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

theorem Komlos.discrepancy_smul (c : ℝ) (A : Matrix m n ℝ) : discrepancy (c • A) = |c| * discrepancy A := by sorry
