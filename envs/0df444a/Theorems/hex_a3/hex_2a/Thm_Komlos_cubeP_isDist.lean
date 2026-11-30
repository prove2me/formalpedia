-- Prove2me | Theorems.hex_a3.hex_2a.Thm_Komlos_cubeP_isDist
-- name    : Komlos.cubeP_isDist
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T11:15:42.461088+00:00
-- url     : https://prove2.me/theorems/a32acd76-6918-56b2-87f4-46497969302f
-- title:
--   Komlos: cube P is Dist
-- statement:
--   The Komlos construction uses the cube P is Dist property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/gdahia/komlos/blob/d802857449234318d557361b1dbb0a27e0258528/Komlos/Cube.lean#L75-L86
-- source:
--   https://github.com/gdahia/komlos/blob/d802857449234318d557361b1dbb0a27e0258528/Komlos/Cube.lean#L75-L86

module
public import Definitions.hex_04.hex_76.Def_Komlos_Grid
public import Definitions.hex_d2.hex_a0.Def_Komlos_Hellinger
public import Definitions.hex_a9.hex_09.Def_Komlos_Cube
set_option autoImplicit true
@[expose] public section
public section
open Komlos
open Finset Finsupp

theorem Komlos.cubeP_isDist {d N : ℕ} (hN : 0 < N) : IsDist (cubeP d N) := by sorry
