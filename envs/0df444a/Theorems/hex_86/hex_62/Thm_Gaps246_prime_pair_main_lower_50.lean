-- Prove2me | Theorems.hex_86.hex_62.Thm_Gaps246_prime_pair_main_lower_50
-- name    : Gaps246.prime_pair_main_lower_50
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T06:39:03.908469+00:00
-- url     : https://prove2.me/theorems/866217fe-e084-50a8-b050-598add8b912b
-- title:
--   Main term lower bound for the retained prime moment
-- statement:
--   For the predicted prime contribution with the retained test, obtain a normalized lower bound arbitrarily close to $(\theta/2-\delta)\sum_m J_{m,\varepsilon}(F)$, with error $O(1/D_0)$. The expected counts use the actual dyadic prime count and reciprocal totients of the combined moduli.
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

theorem Gaps246.prime_pair_main_lower_50
    (ε θ : ℝ) (he : 0 ≤ ε) (he1 : ε ≤ 1) (ht : θ ∈ Set.Ioo (0 : ℝ) 1)
    (hh : θ < 1 / 2) (hr : 1 + ε < 1 / θ)
    (F : EuclideanSpace ℝ (Fin 50) → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) F)
    (hs : Function.support F ⊆ enlargedSimplex 50 ε)
    (δ : ℝ) (hd : δ ∈ Set.Ioo (0 : ℝ) (θ / 2))
    (τ : ℝ) (hτ : 0 < τ) :
    ∃ L B T : ℝ, (θ / 2 - δ) * (∑ m, jEps 50 ε m F) - τ < L ∧
    ∀ N : ℕ, T ≤ (N : ℝ) →
      PG246Weights.scale 50 N δ θ * L - B * PG246Weights.scale 50 N δ θ / D₀ (N : ℝ) ≤
        primeMain 50 N δ θ ε F := by sorry
