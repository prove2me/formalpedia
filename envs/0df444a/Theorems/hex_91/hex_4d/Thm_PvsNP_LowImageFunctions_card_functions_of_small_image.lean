-- Prove2me | Theorems.hex_91.hex_4d.Thm_PvsNP_LowImageFunctions_card_functions_of_small_image
-- name    : PvsNP.LowImageFunctions.card_functions_of_small_image
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-11-27T14:02:39.326316+00:00
-- url     : https://prove2.me/theorems/914dcc06-af78-4180-816a-b08e5ba8fc41
-- title:
--   Counting finite functions with a small image
-- statement:
--   For finite sets I and A and a nonnegative integer k ≤ |I|, the number of functions from I to A that use at most k distinct values is at most binomial(|I|,k) · |A|^k · k^(|I|−k).
-- source:
--   Direct finite counting by representatives and pointers. This gives a small-image bound for a limited-independence address schedule.

import Mathlib

theorem PvsNP.LowImageFunctions.card_functions_of_small_image
    {I A : Type} [Fintype I] [Fintype A] [DecidableEq I] [DecidableEq A]
    (k : ℕ) (room : k ≤ Fintype.card I) :
    Nat.card {f : I → A // ((Finset.univ : Finset I).image f).card ≤ k} ≤
      (Fintype.card I).choose k * ((Fintype.card A)^k * k^(Fintype.card I-k)) := by sorry
