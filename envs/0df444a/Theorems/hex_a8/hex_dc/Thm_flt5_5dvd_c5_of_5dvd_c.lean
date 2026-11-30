-- Prove2me | Theorems.hex_a8.hex_dc.Thm_flt5_5dvd_c5_of_5dvd_c
-- name    : flt5_5dvd_c5_of_5dvd_c
-- status  : Proved
-- author  : @tianyipeng
-- created : 2026-05-12T07:18:50.277173+00:00
-- url     : https://prove2.me/theorems/a8dca992-721e-4ac1-8955-3fc13bda7977
-- statement:
--   If 5|c then 5|c^5. Immediate from dvd_pow.

import Mathlib.Data.Int.Basic

theorem flt5_5dvd_c5_of_5dvd_c (c : ℤ) (h5c : (5 : ℤ) ∣ c) : (5 : ℤ) ∣ c ^ 5 := by sorry
