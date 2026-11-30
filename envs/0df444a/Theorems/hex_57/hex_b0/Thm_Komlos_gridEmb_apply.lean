-- Prove2me | Theorems.hex_57.hex_b0.Thm_Komlos_gridEmb_apply
-- name    : Komlos.gridEmb_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T11:32:21.976415+00:00
-- url     : https://prove2.me/theorems/57b06cc1-c42b-4b43-ae3f-cb6a5c741ef9
-- title:
--   Komlos: grid Emb apply
-- statement:
--   The Komlos construction uses the grid Emb apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/gdahia/komlos/blob/d802857449234318d557361b1dbb0a27e0258528/Komlos/NearInvariant.lean#L37-L38
-- source:
--   https://github.com/gdahia/komlos/blob/d802857449234318d557361b1dbb0a27e0258528/Komlos/NearInvariant.lean#L37-L38

module
public import Definitions.hex_a9.hex_09.Def_Komlos_Cube
public import Definitions.hex_13.hex_ac.Def_Komlos_Transport
public import Definitions.hex_3c.hex_27.Def_Komlos_NearInvariant
set_option autoImplicit true
@[expose] public section
public section
open Komlos
open Finset Finsupp

theorem Komlos.gridEmb_apply (d N : ℕ) (g : Fin d → ℤ) (k : Fin d) :
    gridEmb d N g k = (g k : ℝ) / N := by sorry

attribute [defeq] Komlos.gridEmb_apply
