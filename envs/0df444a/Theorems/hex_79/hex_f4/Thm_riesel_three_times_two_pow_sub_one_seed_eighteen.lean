-- Prove2me | Theorems.hex_79.hex_f4.Thm_riesel_three_times_two_pow_sub_one_seed_eighteen
-- name    : riesel_three_times_two_pow_sub_one_seed_eighteen
-- status  : Proved
-- author  : @bueno_ricardo
-- created : 2026-12-02T03:01:08.111042+00:00
-- url     : https://prove2.me/theorems/79f47d1f-f0b5-5a41-b6b7-c31f8a57ea5c
-- title:
--   A seed-18 Lucas–Lehmer–Riesel criterion for 3·2^s−1
-- statement:
--   For s at least three with residue zero or three modulo four, the integer P=3·2^s−1 is prime if and only if s−2 iterations of x ↦ x²−2 from 18 give zero modulo P.
-- source:
--   Ricardo Marangoni Brandão Bueno, Desenvolvimento RH, HILB-PHIP-001. Companion to https://prove2.me/theorems/3160f228-23c9-5f5a-9462-4833b720f6ec ; inverse Hilbert LCM sequence OEIS A111237.

import Mathlib

theorem riesel_three_times_two_pow_sub_one_seed_eighteen (s : ℕ) (hs : 3 ≤ s) (hc : s%4=0 ∨ s%4=3) :
    let P := 3*2^s-1
    P.Prime ↔ ((fun x : ZMod P => x^2-2)^[s-2]) 18=0 := by sorry
