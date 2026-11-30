-- Prove2me | Theorems.hex_d0.hex_e7.Thm_Kyprianou_Ch02_bvLevyPositiveJumpSumMonotoneAeFromBVV1
-- name    : Kyprianou.Ch02.bvLevyPositiveJumpSumMonotoneAeFromBVV1
-- status  : Open
-- author  : @pageman
-- created : 2026-11-28T08:56:11.208447+00:00
-- url     : https://prove2.me/theorems/d0e71a07-0012-4999-8477-5fc18056042d
-- title:
--   Positive jump sum is a.s. monotone under BV Lévy
-- statement:
--   Let $X$ be a Lévy process that almost surely has locally bounded variation. Write $J^{+}_t$ for the sum of its positive jumps over $(0,t]$. Then almost every path $t\mapsto J^{+}_t(\omega)$ is monotone. This restores the monotonicity half of the subordinator claim after the unrestricted pointwise statement was disproved under Mathlib\'s non-summable `tsum` convention.
-- source:
--   Kyprianou Ch.2; correction of bvLevyPositiveJumpSumMonotonePointwiseV1

import Mathlib
import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch02.bvLevyPositiveJumpSumMonotoneAeFromBVV1
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (X : ℝ≥0 → Ω → ℝ)
    (hX : ProbabilityTheory.IsLevyProcess X P)
    (hBV : ∀ᵐ ω ∂P,
      LocallyBoundedVariationOn (fun t : ℝ≥0 => X t ω) Set.univ) :
    let Jpos : ℝ≥0 → Ω → ℝ := fun t ω =>
      ∑' s : Set.Ioc (0 : ℝ≥0) t,
        max (X s.1 ω -
          Filter.limUnder (nhdsWithin s.1 (Set.Iio s.1)) (fun u => X u ω)) 0
    ∀ᵐ ω ∂P, Monotone (fun t => Jpos t ω) := by sorry
