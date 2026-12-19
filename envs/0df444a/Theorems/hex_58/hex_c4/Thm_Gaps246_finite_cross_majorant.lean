-- Prove2me | Theorems.hex_58.hex_c4.Thm_Gaps246_finite_cross_majorant
-- name    : Gaps246.finite_cross_majorant
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T06:19:27.83216+00:00
-- url     : https://prove2.me/theorems/58c4a025-b44c-5121-81e7-67a9c5c0658f
-- title:
--   Finite Euler product bound for the cross-coordinate Selberg correction
-- statement:
--   For any bounded profile and dimension $k$, the increase in mass from imposing cross-coordinate coprimality is at most $(N/W) M^2 S^k (\prod_{p\le R, p\nmid W}(1+k^2/(p-1)^2)-1)$, where $M$ bounds the absolute profile, $R$ is the enlarged cutoff and $S$ sums reciprocal totients of integers up to $R$ coprime to $W$.
-- source:
--   Adapted from Axiom Math, PrimeGapsLib (Apache 2.0), ForMathlib/NumberTheory and the enlarged sieve definitions, with a prime-coordinate argument. https://github.com/AxiomMath/PrimeGapsLib/tree/1faa7b14e82ddebc2772dfb9153922f01b106477

import Definitions.hex_33.hex_02.Def_PG246_SelbergDiagonal
open PrimeGaps Finset PG246Weights
open scoped PrimeGaps.sieveModulus

theorem Gaps246.finite_cross_majorant {k N : ℕ} (δ θ ε M : ℝ) (F : EuclideanSpace ℝ (Fin k) → ℝ)
    (hf : ∀ x, |F x| ≤ M) :
    let R := ⌊(radius N δ θ) ^ (1+ε)⌋₊
    let P := (Icc 1 R).filter (fun p => p.Prime ∧ p.Coprime (W N))
    let S := ∑ n ∈ Icc 1 R with n.Coprime (W N), 1 / (n.totient : ℝ)
    massMain k N δ θ ε F - independentMass k N δ θ ε F ≤
      (N : ℝ) / (W N : ℝ) * M^2 * S^k *
        ((∏ p ∈ P, (1 + (k:ℝ)^2 / ((p:ℝ)-1)^2)) - 1) := by sorry
