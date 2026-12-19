-- Prove2me | Theorems.hex_6b.hex_74.Thm_Gaps246_unit_cross_error_50
-- name    : Gaps246.unit_cross_error_50
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T06:02:04.688358+00:00
-- url     : https://prove2.me/theorems/6b74b823-66ce-5a9f-9f6b-71a3aa309cc7
-- title:
--   Cross-coordinate coprimality error on the unit simplex in dimension 50
-- statement:
--   For a smooth profile on the standard simplex and radius $N^b$ with $0<b<1/2$, bound the increase in the quadratic form caused by imposing pairwise coprimality on the lcm moduli by $O(\mathrm{scale}/D_0)$.
-- source:
--   Adapted from Axiom Math, PrimeGapsLib (Apache 2.0), ArithmeticFunction/LYTransform, ForMathlib/NumberTheory and Gap246/Sieve/S1. https://github.com/AxiomMath/PrimeGapsLib/tree/1faa7b14e82ddebc2772dfb9153922f01b106477

import Definitions.hex_33.hex_02.Def_PG246_SelbergDiagonal
import Definitions.hex_bb.hex_01.Def_PG246_MassForm
import Definitions.hex_26.hex_02.Def_PG246_EnlargedWeights
import Definitions.hex_06.hex_0b.Def_BoundedPrimeGap_definitions_v2
import Definitions.hex_65.hex_9e.Def_PG246_SieveSums
import Definitions.hex_07.hex_95.Def_PG246_Distribution
import Definitions.hex_b6.hex_b1.Def_PG246_Simplex
open PrimeGaps Finset Gaps246 MeasureTheory
open scoped PrimeGaps.sieveModulus
open scoped PrimeGaps

theorem Gaps246.unit_cross_error_50 (b : ℝ) (hb : b ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (G : EuclideanSpace ℝ (Fin 50) → ℝ) (hg : ContDiff ℝ (⊤ : ℕ∞) G)
    (hs : Function.support G ⊆ 𝓡 50) :
    ∃ A T : ℝ, ∀ N : ℕ, T ≤ (N : ℝ) →
      PG246Weights.massMain 50 N 0 (2*b) 0 G - PG246Weights.independentMass 50 N 0 (2*b) 0 G ≤
        A * PG246Weights.scale 50 N 0 (2*b) / D₀ (N : ℝ) := by sorry
