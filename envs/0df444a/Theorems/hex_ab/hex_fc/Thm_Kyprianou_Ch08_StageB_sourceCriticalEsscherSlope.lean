-- Prove2me | Theorems.hex_ab.hex_fc.Thm_Kyprianou_Ch08_StageB_sourceCriticalEsscherSlope
-- name    : Kyprianou.Ch08.StageB.sourceCriticalEsscherSlope
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:31:00.125207+00:00
-- url     : https://prove2.me/theorems/abfcbf9d-ee05-5e60-88de-4138aa59db60
-- title:
--   Exercise 8.7: finite right slope at the root and critical Esscher coefficient
-- statement:
--   For every nonnegative discount of a Chapter 8 SN source, the right slope at the largest Laplace root is finite and agrees with the selected critical Esscher coefficient.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Theorems.hex_3b.hex_e3.Thm_Kyprianou_Ch08_StageB_sourceUpperPassageTransformV1
import Theorems.hex_29.hex_7b.Thm_Kyprianou_Ch08_StageB_source_result81_filtered_avram_model
import Theorems.hex_3e.hex_c0.Thm_AvramDividend_Classical_levy_laplace_exponent_convexOn_nonnegative
import Theorems.hex_d0.hex_cf.Thm_Kyprianou_Ch08_StageB_rightSecantAndInverseQuotientLimit

open Filter Set MeasureTheory ProbabilityTheory AvramDividend.Classical
  Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch08.StageB.sourceCriticalEsscherSlope (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (D : SpectrallyNegativeModel Ω P)
    (ψ : ℝ → ℝ) (hψ : IsLaplaceExponent (SpectrallyNegativeModel.toData P D) ψ)
    (p : ℝ) (hp : 0 ≤ p) :
    let c := Phi ψ p
    HasFiniteRightSlopeAt ψ c ∧ HasEsscherCoefficientLimit ψ c ∧
      esscherDownCoefficient ψ c p = selectedRightSlope ψ c := by sorry
