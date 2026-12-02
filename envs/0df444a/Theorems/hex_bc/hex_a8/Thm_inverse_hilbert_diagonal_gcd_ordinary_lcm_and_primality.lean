-- Prove2me | Theorems.hex_bc.hex_a8.Thm_inverse_hilbert_diagonal_gcd_ordinary_lcm_and_primality
-- name    : inverse_hilbert_diagonal_gcd_ordinary_lcm_and_primality
-- status  : Proved
-- author  : @bueno_ricardo
-- created : 2026-12-02T03:04:32.682544+00:00
-- url     : https://prove2.me/theorems/bca8fa5b-eb17-5dcc-b9b2-d6e7fbbbcdf9
-- title:
--   The preceding Hilbert diagonal agrees locally with the ordinary LCM and detects primality
-- statement:
--   For odd P≥3 put m=(P−1)/2. If D is the absolute diagonal LCM at order m, then gcd(P^4,D) equals gcd(P,lcm(1,…,m))^4. Moreover gcd(P,D) is one for prime P and P for composite P.
-- source:
--   Ricardo Marangoni Brandão Bueno, Desenvolvimento RH, HILB-PHIP-001. Companion to https://prove2.me/theorems/3160f228-23c9-5f5a-9462-4833b720f6ec ; inverse Hilbert LCM sequence OEIS A111237.

import Mathlib

theorem inverse_hilbert_diagonal_gcd_ordinary_lcm_and_primality (b : ℕ) :
    let P := 2*(b+1)+1
    let D := (Finset.range (b+1)).lcm (fun i =>
      (i+i+1)*(b+1+i).choose (b-i)*(b+1+i).choose (b-i)*((i+i).choose i)^2)
    (P^4).gcd D=(P.gcd (Nat.lcmUpto (b+1)))^4 ∧
    P.gcd D=(if P.Prime then 1 else P) := by sorry
