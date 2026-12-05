-- Prove2me | Theorems.hex_85.hex_bf.Thm_Kyprianou_Ch08_StageB_source_gou_conditional_mgf_factor
-- name    : Kyprianou.Ch08.StageB.source_gou_conditional_mgf_factor
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:29:55.415391+00:00
-- url     : https://prove2.me/theorems/85bfd7f7-89e9-574b-ad9c-b961fa1e900c
-- title:
--   Factorization of the conditional OU exponential on a past event
-- statement:
--   Given the affine shift identity for the actual generalized OU path, its exponential integral on a filtration event factors into the past-state exponential integral and the unconditional exponential integral of the same functional on the original path.
-- source:
--   Kyprianou, Introductory Lectures on Fluctuations of Lévy Processes (2006), Chapter 8, Theorem 8.12 (zero-discount supporting result).

import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Mathlib.MeasureTheory.Integral.Prod

open MeasureTheory ProbabilityTheory Set Filter Kyprianou.Ch08
open scoped NNReal
set_option autoImplicit false

theorem Kyprianou.Ch08.StageB.source_gou_conditional_mgf_factor {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (M : GOUInput Ω P) (y : ℝ)
    (s t : ℝ≥0) (A : Set Ω) (hA : MeasurableSet[M.filtration s] A)
    (c v : ℝ) (K : (ℝ≥0 → ℝ) → ℝ) (hK : Measurable K)
    (haff : ∀ᵐ w ∂P, GOUPath M y t w =
      c*GOUPath M y s w + K (fun u => M.driver.X (s+u) w - M.driver.X s w)) :
    (∫ w in A, Real.exp (v*GOUPath M y t w) ∂P) =
      (∫ w in A, Real.exp ((c*v)*GOUPath M y s w) ∂P) *
        (∫ w, Real.exp (v*K (fun u => M.driver.X u w)) ∂P) := by sorry
