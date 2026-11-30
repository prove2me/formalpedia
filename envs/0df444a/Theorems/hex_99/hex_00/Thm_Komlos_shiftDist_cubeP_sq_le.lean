-- Prove2me | Theorems.hex_99.hex_00.Thm_Komlos_shiftDist_cubeP_sq_le
-- name    : Komlos.shiftDist_cubeP_sq_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T11:17:00.489564+00:00
-- url     : https://prove2.me/theorems/990058f3-ce36-411e-ba69-d0b2ba077890
-- title:
--   Komlos: shift Dist cube P sq le
-- statement:
--   The squared shift distance of `cubeP` is at most `(∑ k, (h k / N) ^ 2) / 12`.
--
--   Source: https://github.com/gdahia/komlos/blob/d802857449234318d557361b1dbb0a27e0258528/Komlos/Cube.lean#L105-L149
-- source:
--   https://github.com/gdahia/komlos/blob/d802857449234318d557361b1dbb0a27e0258528/Komlos/Cube.lean#L105-L149

module
public import Definitions.hex_04.hex_76.Def_Komlos_Grid
public import Definitions.hex_d2.hex_a0.Def_Komlos_Hellinger
public import Definitions.hex_a9.hex_09.Def_Komlos_Cube
set_option autoImplicit true
@[expose] public section
public section
open Komlos
open Finset Finsupp

theorem Komlos.shiftDist_cubeP_sq_le {d N : ℕ} (hN : 0 < N) (h : Fin d → ℤ) :
    shiftDist (cubeP d N) h ^ 2 ≤ (∑ k, ((h k : ℝ) / N) ^ 2) / 12 := by sorry
