-- Prove2me | Theorems.hex_c3.hex_ec.Thm_AHU_FFT_lemma_7_3
-- name    : AHU.FFT.lemma_7_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T12:51:49.236+00:00
-- url     : https://prove2.me/theorems/c3ec6a39-27fc-5ea4-b910-d76209e5e2d3
-- title:
--   Lemma 7.3: the remainder of p(x) modulo x^t − c
-- statement:
--   Let $R$ be a commutative ring, $p(x)=\sum_{j=0}^{2t-1}a_jx^j\in R[x]$ and let $c\in R$ be a constant. Then the remainder of $p(x)/(x^t-c)$ is $r(x)=\sum_{j=0}^{t-1}(a_j+ca_{j+t})x^j$.
--
--   Differences from the source:
--   - encoding: 'the remainder of p(x)/(x^t − c)' → p %ₘ (X ^ t − C c) (Mathlib's division by a monic polynomial); reason: x^t − c is monic for t ≥ 1 and %ₘ is the unique remainder of degree < t; for t = 0 both sides are 0
--   - encoding: coefficients a_0, …, a_{2t−1} → a : ℕ → R, of which only a_0, …, a_{2t−1} are used; reason: Lean convention; same polynomials
-- source:
--   Aho, Hopcroft & Ullman, The Design and Analysis of Computer Algorithms (1974), Lemma 7.3, p. 260

import Mathlib

namespace AHU.FFT

open Polynomial

/-- **Lemma 7.3** (Aho–Hopcroft–Ullman 1974, p. 260). Let `p(x) = ∑_{j=0}^{2t-1} a_j x^j` and let
`c` be a constant (coefficients in a commutative ring `R`). Then the remainder of
`p(x)/(x^t − c)` is `r(x) = ∑_{j=0}^{t-1} (a_j + c a_{j+t}) x^j`. The remainder is Mathlib's
division by the monic polynomial `x^t − c` (`%ₘ`). -/
theorem lemma_7_3 {R : Type*} [CommRing R] (t : ℕ) (a : ℕ → R) (c : R) :
    (∑ j ∈ Finset.range (2 * t), C (a j) * X ^ j) %ₘ (X ^ t - C c) =
      ∑ j ∈ Finset.range t, C (a j + c * a (j + t)) * X ^ j := by sorry

end AHU.FFT
