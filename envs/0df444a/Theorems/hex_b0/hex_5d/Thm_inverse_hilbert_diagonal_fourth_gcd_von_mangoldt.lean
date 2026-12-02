-- Prove2me | Theorems.hex_b0.hex_5d.Thm_inverse_hilbert_diagonal_fourth_gcd_von_mangoldt
-- name    : inverse_hilbert_diagonal_fourth_gcd_von_mangoldt
-- status  : Proved
-- author  : @bueno_ricardo
-- created : 2026-12-02T02:51:12.168838+00:00
-- url     : https://prove2.me/theorems/b05d1a3a-c01e-56d8-b82f-1fbe0562a586
-- title:
--   The von Mangoldt function from a fourth-power gcd of the preceding inverse Hilbert diagonal
-- statement:
--   For every odd integer P at least three, let D be the least common multiple of the absolute diagonal entries of the inverse Hilbert matrix of order (P-1)/2. The fourth power gcd of P^4 and D gives the exact identity Λ(P) = log(P) − log(gcd(P^4,D))/4. The multiplicative integer form is proved in the same theorem.
-- source:
--   Ricardo Marangoni Brandão Bueno, Desenvolvimento RH, HILB-PHIP-001. Companion to https://prove2.me/theorems/3160f228-23c9-5f5a-9462-4833b720f6ec ; inverse Hilbert LCM sequence OEIS A111237.

import Mathlib

theorem inverse_hilbert_diagonal_fourth_gcd_von_mangoldt (r : ℕ) :
    let P := 2*(r+1)+1
    let D := (Finset.range (r+1)).lcm (fun i =>
      (i+i+1)*(r+1+i).choose (r-i)*(r+1+i).choose (r-i)*((i+i).choose i)^2)
    (P^4).gcd D * (if IsPrimePow P then P.minFac else 1)^4 = P^4 ∧
      ArithmeticFunction.vonMangoldt P = Real.log P - Real.log ((P^4).gcd D)/4 := by sorry
