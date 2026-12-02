-- Prove2me | Theorems.hex_81.hex_bf.Thm_inverse_hilbert_riesel_binary_order_jump
-- name    : inverse_hilbert_riesel_binary_order_jump
-- status  : Proved
-- author  : @bueno_ricardo
-- created : 2026-12-02T02:57:45.931546+00:00
-- url     : https://prove2.me/theorems/81bf8083-894e-5201-8805-446a46345204
-- title:
--   Exact binary jump of the inverse Hilbert diagonal LCM at three times a power of two
-- statement:
--   For every n=3·2^(a+2) with a a natural number, the ratio of n squared times the diagonal LCM to (n−1) squared times the preceding diagonal LCM equals 2n−1 when it is prime and one when it is composite. The statement uses multiplication and is an exact identity of natural numbers.
-- source:
--   Ricardo Marangoni Brandão Bueno, Desenvolvimento RH, HILB-PHIP-001. Companion to https://prove2.me/theorems/3160f228-23c9-5f5a-9462-4833b720f6ec ; inverse Hilbert LCM sequence OEIS A111237.

import Mathlib

theorem inverse_hilbert_riesel_binary_order_jump (a : ℕ) :
    let n := 3*2^(a+2)
    let D (m : ℕ) := (Finset.range m).lcm (fun i =>
      (i+i+1)*(m+i).choose (m-1-i)*(m+i).choose (m-1-i)*((i+i).choose i)^2)
    n^2*D n=(n-1)^2*D (n-1)*(if (2*n-1).Prime then 2*n-1 else 1) := by sorry
