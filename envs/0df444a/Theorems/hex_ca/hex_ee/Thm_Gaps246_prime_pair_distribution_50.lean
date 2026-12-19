-- Prove2me | Theorems.hex_ca.hex_ee.Thm_Gaps246_prime_pair_distribution_50
-- name    : Gaps246.prime_pair_distribution_50
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T06:39:03.734767+00:00
-- url     : https://prove2.me/theorems/caeeac0c-9f9e-57ed-9054-23e0000e5ef3
-- title:
--   Aggregate prime-counting discrepancy for short and full divisor pairs
-- statement:
--   Under level of distribution $\theta$, bound the sum of absolute prime count discrepancies over short and full divisor pairs by $O(N/(\log N)^{252})$, uniformly in the allowed residue class. All combined moduli lie below $N^\theta$. The power 252 absorbs the two coefficient bounds and the scale normalization.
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

theorem Gaps246.prime_pair_distribution_50
    (h : Fin 50 → ℕ) (hm : StrictMono h)
    (ha : Finset.Admissible (Finset.image h Finset.univ))
    (ε θ : ℝ) (he : 0 ≤ ε) (he1 : ε ≤ 1) (ht : θ ∈ Set.Ioo (0 : ℝ) 1)
    (hh : θ < 1 / 2) (hr : 1 + ε < 1 / θ)
    (δ : ℝ) (hd : δ ∈ Set.Ioo (0 : ℝ) (θ / 2))
    (hLD : Nat.HasLevelOfDistribution Set.univ θ 1) :
    ∃ C T : ℝ, 0 ≤ C ∧ ∀ N : ℕ, T ≤ (N:ℝ) →
      (∀ m : Fin 50, ∀ d ∈ shortDomain N δ θ ε m, ∀ e ∈ primeDomain N δ θ ε m,
        (pairMod N d e : ℝ) ≤ (N:ℝ)^θ) →
      ∀ v : ZMod (W N), (∀ i, ((v.val : ℤ) + h i).gcd (W N) = 1) →
        primeError h N v δ θ ε ≤ C * N / (Real.log N)^252 := by sorry
