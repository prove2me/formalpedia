-- Prove2me | Theorems.hex_66.hex_62.Thm_Komlos_cubeP_apply
-- name    : Komlos.cubeP_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T11:10:49.778623+00:00
-- url     : https://prove2.me/theorems/66621e56-0e17-4c2c-88ae-cc5552eddf98
-- title:
--   Komlos: cube P apply
-- statement:
--   The Komlos construction uses the cube P apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/gdahia/komlos/blob/d802857449234318d557361b1dbb0a27e0258528/Komlos/Cube.lean#L55-L56
-- source:
--   https://github.com/gdahia/komlos/blob/d802857449234318d557361b1dbb0a27e0258528/Komlos/Cube.lean#L55-L56

module
public import Definitions.hex_04.hex_76.Def_Komlos_Grid
public import Definitions.hex_d2.hex_a0.Def_Komlos_Hellinger
public import Definitions.hex_a9.hex_09.Def_Komlos_Cube
set_option autoImplicit true
@[expose] public section
public section
open Komlos
open Finset Finsupp

theorem Komlos.cubeP_apply (d N : ℕ) (g : Fin d → ℤ) : cubeP d N g = cubeF d N g ^ 2 := by sorry
