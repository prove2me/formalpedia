-- Prove2me | Theorems.hex_85.hex_f8.Thm_Komlos_sum_gridF_sub_sq_le
-- name    : Komlos.sum_gridF_sub_sq_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T10:24:27.954995+00:00
-- url     : https://prove2.me/theorems/85f83e08-15ea-5a0e-b1fe-0722b6efa5b0
-- title:
--   Komlos: sum grid F sub sq le
-- statement:
--   The squared `L²` distance between `gridF N` and its translate by `m` is at most
--   `m ^ 2 / (12 * N ^ 2)`.
--
--   Source: https://github.com/gdahia/komlos/blob/d802857449234318d557361b1dbb0a27e0258528/Komlos/Grid.lean#L81-L88
-- source:
--   https://github.com/gdahia/komlos/blob/d802857449234318d557361b1dbb0a27e0258528/Komlos/Grid.lean#L81-L88

module
public import Definitions.hex_64.hex_7b.Def_Komlos_Tent
public import Definitions.hex_04.hex_76.Def_Komlos_Grid
set_option autoImplicit true
@[expose] public section
public section
open Komlos
open Finset

theorem Komlos.sum_gridF_sub_sq_le {N : ℕ} (hN : 0 < N) (m : ℤ) (K : Finset ℤ) :
    ∑ j ∈ K, (gridF N j - gridF N (j - m)) ^ 2 ≤ (m : ℝ) ^ 2 / (12 * (N : ℝ) ^ 2) := by sorry
