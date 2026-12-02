-- Prove2me | Theorems.hex_89.hex_42.Thm_inverse_hilbert_rank_one_order_step
-- name    : inverse_hilbert_rank_one_order_step
-- status  : Proved
-- author  : @bueno_ricardo
-- created : 2026-12-02T02:51:04.088952+00:00
-- url     : https://prove2.me/theorems/894240b1-02ab-59b3-8949-046462715036
-- title:
--   The rank-one step between consecutive inverse Hilbert matrices
-- statement:
--   After padding the smaller matrix with zeros, the difference between the absolute-entry inverse Hilbert matrices in consecutive orders is the outer product of the vector of shifted Legendre coefficient magnitudes times the odd number 2r+3. The identity holds also on the newly added border.
-- source:
--   Ricardo Marangoni Brandão Bueno, Desenvolvimento RH, HILB-PHIP-001. Companion to https://prove2.me/theorems/3160f228-23c9-5f5a-9462-4833b720f6ec ; inverse Hilbert LCM sequence OEIS A111237.

import Mathlib

theorem inverse_hilbert_rank_one_order_step (r i j : ℕ) (hi : i≤r+1) (hj : j≤r+1) :
    let E (a x y : ℕ) := (x+y+1)*(a+1+x).choose (a-y)*(a+1+y).choose (a-x)*((x+y).choose x)^2
    let V (k : ℕ) := (r+1).choose k*(r+1+k).choose k
    E (r+1) i j=(if i≤r ∧ j≤r then E r i j else 0)+(2*(r+1)+1)*V i*V j := by sorry
