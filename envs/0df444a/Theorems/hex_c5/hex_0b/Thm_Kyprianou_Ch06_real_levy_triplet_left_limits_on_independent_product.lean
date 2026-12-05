-- Prove2me | Theorems.hex_c5.hex_0b.Thm_Kyprianou_Ch06_real_levy_triplet_left_limits_on_independent_product
-- name    : Kyprianou.Ch06.real_levy_triplet_left_limits_on_independent_product
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T11:59:37.183384+00:00
-- url     : https://prove2.me/theorems/c50b2233-5254-52ec-8ae5-5be6b7204f63
-- title:
--   Real Lévy path and exact triplet on an independent product space
-- statement:
--   On taking the product of its probability space with any independent probability coordinate, a real Lévy process lifted via the first projection retains its exact Lévy–Khintchine triplet and its left-limit version. This lets one add a clock without changing the process or its characteristics.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_d8.hex_4e.Def_Kyprianou_Ch06_LevyKhintchineTriple
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal
open Kyprianou.Ch06 Kyprianou.Ch05

/-- Lift a real Lévy process, its exact triplet, and its left-limit
version to a product with an independent probability coordinate.
This allows all exponential rates to use a single original process. -/

theorem Kyprianou.Ch06.real_levy_triplet_left_limits_on_independent_product {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z]
    (P : Measure Ω) (Q : Measure Z) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (X XL : ℝ≥0 → Ω → ℝ) (b : ℝ) (σ₂ : ℝ≥0) (ν : Measure ℝ)
    (hX : IsRealLevyProcess P X) (hT : IsLevyKhintchineTriplet P X b σ₂ ν)
    (hLeft : IsLeftLimitVersion P X XL) :
    let Y : ℝ≥0 → Ω × Z → ℝ := fun t z => X t z.1
    let YL : ℝ≥0 → Ω × Z → ℝ := fun t z => XL t z.1
    IsRealLevyProcess (P.prod Q) Y ∧ IsLevyKhintchineTriplet (P.prod Q) Y b σ₂ ν ∧
      IsLeftLimitVersion (P.prod Q) Y YL := by sorry
