-- Prove2me | Theorems.hex_4e.hex_0c.Thm_Komlos_sum_gridF_sub_sq
-- name    : Komlos.sum_gridF_sub_sq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T09:51:54.894269+00:00
-- url     : https://prove2.me/theorems/4e0cb5d5-fc2d-47e4-b8ca-2ed7845f94ba
-- title:
--   Komlos: sum grid F sub sq
-- statement:
--   `gridF N ^ 2` has total mass `1`, computed on any `Finset` containing the support of the
--   translate `gridF N (· - m)`.
--
--   Source: https://github.com/gdahia/komlos/blob/d802857449234318d557361b1dbb0a27e0258528/Komlos/Grid.lean#L66-L71
-- source:
--   https://github.com/gdahia/komlos/blob/d802857449234318d557361b1dbb0a27e0258528/Komlos/Grid.lean#L66-L71

module
public import Definitions.hex_64.hex_7b.Def_Komlos_Tent
public import Definitions.hex_04.hex_76.Def_Komlos_Grid
set_option autoImplicit true
@[expose] public section
public section
open Komlos
open Finset

theorem Komlos.sum_gridF_sub_sq {N : ℕ} (hN : 0 < N) (m : ℤ) {K : Finset ℤ}
    (hK : Function.support (fun j ↦ gridF N (j - m)) ⊆ K) : ∑ j ∈ K, gridF N (j - m) ^ 2 = 1 := by sorry
