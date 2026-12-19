-- Prove2me | Theorems.hex_63.hex_8d.Thm_Gaps246_prime_pair_comparison
-- name    : Gaps246.prime_pair_comparison
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T06:36:54.404338+00:00
-- url     : https://prove2.me/theorems/638d597f-1fd0-5914-8f96-858af436003c
-- title:
--   Finite bilinear lower bound for the enlarged prime moment
-- statement:
--   Compare the square of the full divisor sum with twice its product with the retained sum minus the retained square. If each pair coefficient is bounded by $C$, the prime moment is at least the predicted contribution minus $C$ times the total absolute counting error.
-- source:
--   Adapted from Axiom Math, PrimeGapsLib (Apache 2.0), Gap246/Sieve/S2 and Sieve/Transforms/YmFromY, with a direct bilinear comparison. https://github.com/AxiomMath/PrimeGapsLib/tree/1faa7b14e82ddebc2772dfb9153922f01b106477

import Definitions.hex_82.hex_8e.Def_PG246_PrimePairs
import Definitions.hex_26.hex_02.Def_PG246_EnlargedWeights
import Definitions.hex_06.hex_0b.Def_BoundedPrimeGap_definitions_v2
import Definitions.hex_65.hex_9e.Def_PG246_SieveSums
import Definitions.hex_07.hex_95.Def_PG246_Distribution
import Definitions.hex_b6.hex_b1.Def_PG246_Simplex
open PrimeGaps Finset Gaps246 MeasureTheory
open scoped PrimeGaps.sieveModulus
open PG246Weights

theorem Gaps246.prime_pair_comparison {k N : ℕ} (h : Fin k → ℕ) (v : ZMod (W N)) (δ θ ε : ℝ)
    (F : EuclideanSpace ℝ (Fin k) → ℝ)
    (hr : ⌊radius N δ θ ^ (1+ε)⌋₊ ≤ N) (C : ℝ)
    (hc : ∀ m : Fin k, ∀ d ∈ shortDomain N δ θ ε m, ∀ e ∈ primeDomain N δ θ ε m,
      |pairCoeff N δ θ ε m F d e| ≤ C) :
    primeMain k N δ θ ε F - C * primeError h N v δ θ ε ≤
      S₂ h (lambdaEps k N δ θ ε F) N v := by sorry
