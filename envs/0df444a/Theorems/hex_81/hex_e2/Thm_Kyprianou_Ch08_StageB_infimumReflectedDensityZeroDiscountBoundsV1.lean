-- Prove2me | Theorems.hex_81.hex_e2.Thm_Kyprianou_Ch08_StageB_infimumReflectedDensityZeroDiscountBoundsV1
-- name    : Kyprianou.Ch08.StageB.infimumReflectedDensityZeroDiscountBoundsV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:19:02.96605+00:00
-- url     : https://prove2.me/theorems/81e2dcb9-817c-5db5-96d5-fb911efd444d
-- title:
--   The reflected scale density converges under a common bound as discount vanishes
-- statement:
--   Along positive discounts 1/(n+1), the candidate density for an infimum-reflected process killed at an upper barrier is measurable, uniformly bounded on the spatial interval, and converges pointwise to its zero-discount candidate.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D
import Theorems.hex_9d.hex_54.Thm_Kyprianou_Ch08_StageB_source_result8_3_v2
import Theorems.hex_f8.hex_8a.Thm_Kyprianou_Ch08_StageB_source_result8_5_v2
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Tactic.Linarith

open MeasureTheory ProbabilityTheory Set Filter Topology Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal Classical
set_option autoImplicit false

theorem Kyprianou.Ch08.StageB.infimumReflectedDensityZeroDiscountBoundsV1 (ψ : ℝ → ℝ) (W : ℝ → ℝ → ℝ) (hW : HasSourceScaleFamily ψ W)
    (x a : ℝ) (hx : 0 ≤ x) (ha : 0 < a) :
    let d : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
    let G : ℕ → ℝ → ℝ≥0∞ := fun n y => ENNReal.ofReal
      (W (d n) (a-y) * Zscale (d n) (W (d n)) x / Zscale (d n) (W (d n)) a -
        W (d n) (x-y))
    ∃ M : ℝ, 0 ≤ M ∧ (∀ n, Measurable (G n)) ∧
      (∀ n y, y ∈ Ico 0 a → G n y ≤ ENNReal.ofReal M) ∧
      ∀ y : ℝ, Tendsto (fun n => G n y) atTop
        (𝓝 (ENNReal.ofReal (W 0 (a-y) - W 0 (x-y)))) := by sorry
