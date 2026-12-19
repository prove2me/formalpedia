-- Prove2me | Theorems.hex_bd.hex_22.Thm_Gaps246_enlarged_mass_upper_50
-- name    : Gaps246.enlarged_mass_upper_50
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T05:44:09.915774+00:00
-- url     : https://prove2.me/theorems/bd22e7a9-34d8-57d6-9b92-86276adb93d5
-- title:
--   Upper bound for the enlarged Selberg mass in dimension 50
-- statement:
--   For a strictly increasing admissible 50-tuple and a smooth profile supported on the enlarged simplex, the normalized sieve mass is at most $\int F^2+O(1/D_0)$ uniformly over permissible residue classes.
-- source:
--   Adapted from Axiom Math, PrimeGapsLib (Apache 2.0), Gap246/Sieve/Weight and Sieve/Common/S2mEvalAssembly. https://github.com/AxiomMath/PrimeGapsLib/tree/1faa7b14e82ddebc2772dfb9153922f01b106477

import Definitions.hex_26.hex_02.Def_PG246_EnlargedWeights
import Definitions.hex_06.hex_0b.Def_BoundedPrimeGap_definitions_v2
import Definitions.hex_65.hex_9e.Def_PG246_SieveSums
import Definitions.hex_07.hex_95.Def_PG246_Distribution
import Definitions.hex_b6.hex_b1.Def_PG246_Simplex
open PrimeGaps Finset Gaps246 MeasureTheory
open scoped PrimeGaps.sieveModulus

theorem Gaps246.enlarged_mass_upper_50
    (h : Fin 50 → ℕ) (hm : StrictMono h)
    (ha : Finset.Admissible (Finset.image h Finset.univ))
    (ε θ : ℝ) (he : 0 ≤ ε) (he1 : ε ≤ 1) (ht : θ ∈ Set.Ioo (0 : ℝ) 1)
    (hh : θ < 1 / 2) (hr : 1 + ε < 1 / θ)
    (F : EuclideanSpace ℝ (Fin 50) → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) F)
    (hs : Function.support F ⊆ enlargedSimplex 50 ε)
    (δ : ℝ) (hd : δ ∈ Set.Ioo (0 : ℝ) (θ / 2)) :
    ∃ A T : ℝ,
    ∀ N : ℕ, T ≤ (N : ℝ) → ∀ v : ZMod (W N),
      (∀ i, ((v.val : ℤ) + h i).gcd (W N) = 1) →
      S₁ h (PG246Weights.lambdaEps 50 N δ θ ε F) N v ≤
        PG246Weights.scale 50 N δ θ * (∫ x in enlargedSimplex 50 ε, (F x) ^ 2) +
        A * PG246Weights.scale 50 N δ θ / D₀ (N : ℝ) := by sorry
