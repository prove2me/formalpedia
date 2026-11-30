-- Prove2me | Theorems.hex_5d.hex_ff.Thm_Komlos_support_gridF_subset_shiftBox
-- name    : Komlos.support_gridF_subset_shiftBox
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T11:16:19.655835+00:00
-- url     : https://prove2.me/theorems/5dff4035-b1c4-5867-b484-757255fac086
-- title:
--   Komlos: support grid F subset shift Box
-- statement:
--   The Komlos construction uses the support grid F subset shift Box property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/gdahia/komlos/blob/d802857449234318d557361b1dbb0a27e0258528/Komlos/Cube.lean#L93-L95
-- source:
--   https://github.com/gdahia/komlos/blob/d802857449234318d557361b1dbb0a27e0258528/Komlos/Cube.lean#L93-L95

module
public import Definitions.hex_04.hex_76.Def_Komlos_Grid
public import Definitions.hex_d2.hex_a0.Def_Komlos_Hellinger
public import Definitions.hex_a9.hex_09.Def_Komlos_Cube
set_option autoImplicit true
@[expose] public section
public section
open Komlos
open Finset Finsupp

theorem Komlos.support_gridF_subset_shiftBox {d : ℕ} (N : ℕ) (h : Fin d → ℤ) :
    Function.support (gridF N) ⊆ shiftBox N h := by sorry
