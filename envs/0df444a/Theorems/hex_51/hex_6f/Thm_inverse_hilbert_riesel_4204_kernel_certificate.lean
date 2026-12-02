-- Prove2me | Theorems.hex_51.hex_6f.Thm_inverse_hilbert_riesel_4204_kernel_certificate
-- name    : inverse_hilbert_riesel_4204_kernel_certificate
-- status  : Proved
-- author  : @bueno_ricardo
-- created : 2026-12-02T03:05:52.7725+00:00
-- url     : https://prove2.me/theorems/516f1e11-8d7a-5763-9651-899ff3a4c39c
-- title:
--   Kernel certificate of the prime 3·2^4204−1 and the exact Hilbert LCM jump
-- statement:
--   At exponent s=4204, P=3·2^s−1 is prime, the seed-18 recurrence gives zero after 4202 iterations, and the normalized diagonal LCM jump at order 3·2^(s−1) equals P.
-- source:
--   Ricardo Marangoni Brandão Bueno, Desenvolvimento RH, HILB-PHIP-001. Companion to https://prove2.me/theorems/3160f228-23c9-5f5a-9462-4833b720f6ec ; inverse Hilbert LCM sequence OEIS A111237.

import Mathlib

theorem inverse_hilbert_riesel_4204_kernel_certificate (s : ℕ) (hs : s=4204) :
    let P := 3*2^s-1
    let n := 3*2^(s-1)
    let D (m : ℕ) := (Finset.range m).lcm (fun i =>
      (i+i+1)*(m+i).choose (m-1-i)*(m+i).choose (m-1-i)*((i+i).choose i)^2)
    P.Prime ∧ ((fun x : ZMod P => x^2-2)^[s-2]) 18=0 ∧
      n^2*D n=(n-1)^2*D (n-1)*P := by sorry
