-- Prove2me | Theorems.hex_7d.hex_58.Thm_Gaps246_prime_pair_crt_envelope
-- name    : Gaps246.prime_pair_crt_envelope
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T06:48:41.692825+00:00
-- url     : https://prove2.me/theorems/7d58bd3f-b513-5739-9014-ce22336fbd95
-- title:
--   Uniform Chinese remainder bound for shifted prime pairs
-- statement:
--   For sufficiently large $N$, each pair has error bounded by a fixed constant times one plus the maximal reduced residue class prime discrepancy on $(N,2N]$ at its combined modulus. The constant absorbs the boundary shift.
-- source:
--   Adapted from Axiom Math, PrimeGapsLib (Apache 2.0), Sieve/S2m/CRT and Sieve/S2m/Error. https://github.com/AxiomMath/PrimeGapsLib/tree/1faa7b14e82ddebc2772dfb9153922f01b106477

import Definitions.hex_82.hex_8e.Def_PG246_PrimePairs
import Definitions.hex_26.hex_02.Def_PG246_EnlargedWeights
import Definitions.hex_06.hex_0b.Def_BoundedPrimeGap_definitions_v2
import Definitions.hex_65.hex_9e.Def_PG246_SieveSums
import Definitions.hex_07.hex_95.Def_PG246_Distribution
import Definitions.hex_b6.hex_b1.Def_PG246_Simplex
open PrimeGaps Finset Gaps246 MeasureTheory
open scoped PrimeGaps.sieveModulus
open PG246Weights
open scoped ArithmeticFunction.zeta

theorem Gaps246.prime_pair_crt_envelope {k : ℕ} (h : Fin k → ℕ) (hm : StrictMono h) (δ θ ε : ℝ) :
    ∃ C T : ℝ, 0 ≤ C ∧ ∀ N : ℕ, T ≤ (N:ℝ) →
      ∀ v : ZMod (W N), (∀ i, ((v.val : ℤ) + h i).gcd (W N) = 1) →
      ∀ m : Fin k, ∀ d ∈ shortDomain N δ θ ε m, ∀ e ∈ primeDomain N δ θ ε m,
        |primeHits h N v m d e - expectedHits N d e| ≤
          C * (fun (N q : ℕ) => (1:ℝ) + ⨆ a : (ZMod q)ˣ,
        |((#{n ∈ Ioc N (2*N) | n.Prime ∧ ((n : ℕ) : ZMod q) = a.val}) : ℝ) -
          ((#{n ∈ Ioc N (2*N) | n.Prime}) : ℝ) / q.totient|) N (pairMod N d e) := by sorry
