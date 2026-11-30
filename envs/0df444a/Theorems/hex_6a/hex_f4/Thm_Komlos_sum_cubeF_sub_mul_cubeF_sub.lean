-- Prove2me | Theorems.hex_6a.hex_f4.Thm_Komlos_sum_cubeF_sub_mul_cubeF_sub
-- name    : Komlos.sum_cubeF_sub_mul_cubeF_sub
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T11:11:51.611804+00:00
-- url     : https://prove2.me/theorems/6af491f8-c234-430e-91dd-e472a2d81707
-- title:
--   Komlos: sum cube F sub mul cube F sub
-- statement:
--   The correlation of two translates of `cubeF` is the product of their coordinate correlations.
--
--   Source: https://github.com/gdahia/komlos/blob/d802857449234318d557361b1dbb0a27e0258528/Komlos/Cube.lean#L65-L68
-- source:
--   https://github.com/gdahia/komlos/blob/d802857449234318d557361b1dbb0a27e0258528/Komlos/Cube.lean#L65-L68

module
public import Definitions.hex_04.hex_76.Def_Komlos_Grid
public import Definitions.hex_d2.hex_a0.Def_Komlos_Hellinger
public import Definitions.hex_a9.hex_09.Def_Komlos_Cube
set_option autoImplicit true
@[expose] public section
public section
open Komlos
open Finset Finsupp

theorem Komlos.sum_cubeF_sub_mul_cubeF_sub (d N : ℕ) (K : Finset ℤ) (a b : Fin d → ℤ) :
    ∑ g ∈ Fintype.piFinset (fun _ ↦ K), cubeF d N (g - a) * cubeF d N (g - b)
      = ∏ k, ∑ j ∈ K, gridF N (j - a k) * gridF N (j - b k) := by sorry
