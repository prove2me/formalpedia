-- Prove2me | Theorems.hex_72.hex_22.Thm_BoundedPrimeGap_dhl_50_2_of_moment_bounds
-- name    : BoundedPrimeGap.dhl_50_2_of_moment_bounds
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-18T20:44:03.23488+00:00
-- url     : https://prove2.me/theorems/7222d589-4ec9-5062-9fde-9016da545949
-- title:
--   Reduction of DHL(50,2) to one-sided sieve moment estimates
-- statement:
--   Assume that for every admissible increasing 50-tuple and each allowed smooth test function, arbitrarily large scales admit simultaneous one-sided bounds on the two normalized sieve sums, with any positive additive error, for every compatible residue class. Then DHL(50,2) holds. The distribution and smooth-witness inputs are proved independently.
-- source:
--   Axiom Math, PrimeGapsLib (Apache 2.0), https://github.com/AxiomMath/PrimeGapsLib/tree/1faa7b14e82ddebc2772dfb9153922f01b106477/PrimeGapsTheory/NumberTheory/BombieriVinogradov.lean and Gap246/Endgame/Main.lean. Bridge from https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/5700d4418ce6c88fe01de4c2b3ab259c57c3ebc9/ElliottHalberstam/ElliottHalberstam/PrimeGapsBridge.lean

import Definitions.hex_06.hex_0b.Def_BoundedPrimeGap_definitions_v2
import Definitions.hex_65.hex_9e.Def_PG246_SieveSums
import Definitions.hex_07.hex_95.Def_PG246_Distribution
import Definitions.hex_b6.hex_b1.Def_PG246_Simplex
open PrimeGaps Finset Gaps246 MeasureTheory
open scoped PrimeGaps.sieveModulus

theorem BoundedPrimeGap.dhl_50_2_of_moment_bounds
    (moments : ∀ (h : Fin 50 → ℕ), StrictMono h →
      Finset.Admissible (Finset.image h Finset.univ) →
      ∀ ε θ : ℝ, 0 ≤ ε → ε ≤ 1 → θ ∈ Set.Ioo (0 : ℝ) 1 → θ < 1 / 2 →
        1 + ε < 1 / θ → Nat.HasLevelOfDistribution Set.univ θ 1 →
      ∀ F : EuclideanSpace ℝ (Fin 50) → ℝ, ContDiff ℝ (⊤ : ℕ∞) F →
        Function.support F ⊆ enlargedSimplex 50 ε →
      ∀ δ : ℝ, δ ∈ Set.Ioo (0 : ℝ) (θ / 2) → (1 + ε) * θ < 1 →
      ∀ η : ℝ, 0 < η → ∀ M : ℕ, ∃ N : ℕ, M ≤ N ∧ ∀ v : ZMod (W N),
        (∀ i, ((v.val : ℤ) + h i).gcd (W N) = 1) →
        ∃ (l : (Fin 50 → ℕ) → ℝ) (c : ℝ), 0 < c ∧
          S₁ h l N v ≤ c * ((∫ x in enlargedSimplex 50 ε, (F x) ^ 2) + η) ∧
          c * ((θ / 2 - δ) * (∑ m, jEps 50 ε m F) - η) ≤ S₂ h l N v) :
    BoundedPrimeGap.DHL 50 2 := by sorry
