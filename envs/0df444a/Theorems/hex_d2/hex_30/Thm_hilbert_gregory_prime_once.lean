-- Prove2me | Theorems.hex_d2.hex_30.Thm_hilbert_gregory_prime_once
-- name    : hilbert_gregory_prime_once
-- status  : Proved
-- author  : @bueno_ricardo
-- created : 2026-12-02T00:35:39.531587+00:00
-- url     : https://prove2.me/theorems/d230d6ee-1be6-56c0-8f2e-c5975e2963fe
-- title:
--   A common prime of exact multiplicity one in Hilbert and Gregory formulas
-- statement:
--   Let n ≥ 2 and assume p = 2n−1 is prime. Each of three positive integers is divisible by p exactly once: the least common denominator of the rational coefficients of the Gregory pair polynomial, the lcm of the absolute inverse Hilbert entries, and the reciprocal Hilbert determinant. The formal statement uses the explicit finite coefficient, binomial-entry and determinant-product formulas, with r = n−1.
-- source:
--   Ricardo Marangoni Brandão Bueno, Desenvolvimento RH, PF29, C.11 and the Hilbert–Gregory notebook. Classical Hilbert formulas: N. J. Higham, https://nhigham.com/2020/06/30/what-is-the-hilbert-matrix/

import Mathlib

theorem hilbert_gregory_prime_once (r p : ℕ) (hr : 0 < r)
    (hp : p.Prime) (hpr : p = 2*r+1) :
    let m := 2*r
    let F := m.factorial
    let G : Polynomial ℤ := ∏ j ∈ Finset.range m,
      (Polynomial.X - Polynomial.C (2*(j : ℤ)+1))
    let lower (k : ℕ) : ℤ := ∑ l ∈ Finset.range (m+1),
      if k ≤ l ∧ l-k < m ∧ Even k then
        (-1 : ℤ)^(k/2) * G.coeff l * (2 : ℤ)^(l+1) *
          (l.choose k : ℤ) * ((F / (l-k+1) : ℕ) : ℤ)
      else 0
    let q (k : ℕ) : ℚ := Rat.divInt
      ((p : ℤ)*lower k + (if k = 0 then ((2^(m+1)*F : ℕ) : ℤ) else 0))
      ((p * (2^m*F^2) : ℕ) : ℤ)
    let entry (ij : ℕ × ℕ) := (ij.1+ij.2+1) *
      (r+1+ij.1).choose (r-ij.2) * (r+1+ij.2).choose (r-ij.1) *
      (ij.1+ij.2).choose ij.1 ^ 2
    let s := Finset.range (r+1)
    let once (v : ℕ) := p ∣ v ∧ ¬ p^2 ∣ v
    once ((Finset.range (m+1)).lcm (fun k => (q k).den)) ∧
      once ((s ×ˢ s).lcm entry) ∧
      once (∏ j ∈ s, ((2*j+1) * (2*j).choose j ^ 2)) := by sorry
