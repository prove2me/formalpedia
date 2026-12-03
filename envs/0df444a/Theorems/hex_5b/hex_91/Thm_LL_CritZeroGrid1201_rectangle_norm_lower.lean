-- Prove2me | Theorems.hex_5b.hex_91.Thm_LL_CritZeroGrid1201_rectangle_norm_lower
-- name    : LL_CritZeroGrid1201.rectangle_norm_lower
-- status  : Proved
-- author  : @dErrelict
-- created : 2026-12-03T01:29:40.522535+00:00
-- url     : https://prove2.me/theorems/5b916593-c344-599b-bad5-c341e8e34452
-- title:
--   Complex modulus lower bound from a rectangular enclosure
-- statement:
--   The sum of the squared distances of the real and imaginary coordinate intervals from zero bounds the squared modulus of any point in the rectangle from below.
-- source:
--   Numerical certificate for https://prove2.me/theorems/07ca50ce-4024-5d6f-9494-b350a4e89f6f

import Mathlib

theorem LL_CritZeroGrid1201.rectangle_norm_lower (z : ℂ) (a b c d r : ℝ)
    (ha : a ≤ z.re) (hb : z.re ≤ b) (hc : c ≤ z.im) (hd : z.im ≤ d)
    (hr : 0 ≤ r)
    (h : r ^ 2 ≤ (max 0 (max a (-b))) ^ 2 + (max 0 (max c (-d))) ^ 2) :
    r ≤ ‖z‖ := by sorry
