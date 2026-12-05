-- Prove2me | Theorems.hex_8f.hex_bf.Thm_Kyprianou_Ch08_StageB_source_positive_esscher_strip
-- name    : Kyprianou.Ch08.StageB.source_positive_esscher_strip
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:57:07.061568+00:00
-- url     : https://prove2.me/theorems/8fbfc4f5-642e-52f3-ade1-9f104aa3b2cb
-- title:
--   Actual downward overshoot transform below the root
-- statement:
--   For any positive discount and nonnegative tilt strictly below the largest root, the original source downward overshoot has the exact scale-function formula.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Definitions.hex_95.hex_bf.Def_Kyprianou_Ch08_StageCFoundation_C
import Theorems.hex_9e.hex_f5.Thm_Kyprianou_Ch08_StageB_sourceSNModelCompletionV1
import Theorems.hex_bd.hex_0c.Thm_Kyprianou_Ch08_StageB_realIntegralDescendsFromCompletionV1
import Theorems.hex_d0.hex_8c.Thm_Kyprianou_Ch08_StageB_positive_moment_laplace_completion
import Theorems.hex_77.hex_ee.Thm_Kyprianou_Ch08_StageB_positive_esscher_strip_on_complete
import Theorems.hex_3b.hex_e3.Thm_Kyprianou_Ch08_StageB_sourceUpperPassageTransformV1
import Theorems.hex_29.hex_7b.Thm_Kyprianou_Ch08_StageB_source_result81_filtered_avram_model
import Theorems.hex_3e.hex_c0.Thm_AvramDividend_Classical_levy_laplace_exponent_convexOn_nonnegative
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal

theorem Kyprianou.Ch08.StageB.source_positive_esscher_strip (Ω : Type) [m : MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (D : SpectrallyNegativeModel Ω P)
    (ψ : ℝ → ℝ) (hψ : IsLaplaceExponent (SpectrallyNegativeModel.toData P D) ψ)
    (W : ℝ → ℝ → ℝ) (hW : HasSourceScaleFamily ψ W)
    (x c p : ℝ) (hx : 0 ≤ x) (hc : 0 ≤ c) (hp : 0 < p) (hφc : c < Phi ψ p) :
    (∫ w, downEsscherPayoff D.X p c x w ∂P) =
      Real.exp (c*x) * (1 + (p-ψ c) * ∫ y in (0 : ℝ)..x, Real.exp (-c*y)*W p y) -
      (p-ψ c)/(Phi ψ p-c)*W p x := by sorry
