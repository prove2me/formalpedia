-- Prove2me | Theorems.hex_ad.hex_f1.Thm_Gaps246_enlarged_quadratic_form_50
-- name    : Gaps246.enlarged_quadratic_form_50
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T05:52:49.71829+00:00
-- url     : https://prove2.me/theorems/adf1dcbf-f6f0-5f05-bea5-039e91fbf92a
-- title:
--   Upper bound for the shift-independent Selberg quadratic form in dimension 50
-- statement:
--   Bound the coprime divisor quadratic form for the enlarged weights by the common scale times the integral of $F^2$, up to an error of order $1/D_0$ relative to the scale. This estimate contains neither shift variables nor a residue class.
-- source:
--   Adapted from Axiom Math, PrimeGapsLib (Apache 2.0), Sieve/CRT, Sieve/S1/CRT and Gap246/Sieve/Weight. https://github.com/AxiomMath/PrimeGapsLib/tree/1faa7b14e82ddebc2772dfb9153922f01b106477

import Definitions.hex_bb.hex_01.Def_PG246_MassForm
import Definitions.hex_26.hex_02.Def_PG246_EnlargedWeights
import Definitions.hex_06.hex_0b.Def_BoundedPrimeGap_definitions_v2
import Definitions.hex_65.hex_9e.Def_PG246_SieveSums
import Definitions.hex_07.hex_95.Def_PG246_Distribution
import Definitions.hex_b6.hex_b1.Def_PG246_Simplex
open PrimeGaps Finset Gaps246 MeasureTheory
open scoped PrimeGaps.sieveModulus

theorem Gaps246.enlarged_quadratic_form_50
    (ε θ : ℝ) (he : 0 ≤ ε) (he1 : ε ≤ 1) (ht : θ ∈ Set.Ioo (0 : ℝ) 1)
    (hh : θ < 1 / 2) (hr : 1 + ε < 1 / θ)
    (F : EuclideanSpace ℝ (Fin 50) → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) F)
    (hs : Function.support F ⊆ enlargedSimplex 50 ε)
    (δ : ℝ) (hd : δ ∈ Set.Ioo (0 : ℝ) (θ / 2)) :
    ∃ A T : ℝ, ∀ N : ℕ, T ≤ (N : ℝ) →
      PG246Weights.massMain 50 N δ θ ε F ≤
        PG246Weights.scale 50 N δ θ * (∫ x in enlargedSimplex 50 ε, (F x) ^ 2) +
        A * PG246Weights.scale 50 N δ θ / D₀ (N : ℝ) := by sorry
