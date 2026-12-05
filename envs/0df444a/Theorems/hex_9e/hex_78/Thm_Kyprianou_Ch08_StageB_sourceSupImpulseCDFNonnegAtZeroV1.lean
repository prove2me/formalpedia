-- Prove2me | Theorems.hex_9e.hex_78.Thm_Kyprianou_Ch08_StageB_sourceSupImpulseCDFNonnegAtZeroV1
-- name    : Kyprianou.Ch08.StageB.sourceSupImpulseCDFNonnegAtZeroV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T14:05:17.002289+00:00
-- url     : https://prove2.me/theorems/9e788bee-26d8-510e-b423-5fbf7921487f
-- title:
--   The nonsingular fixed-grid real occupation CDF expression stays nonnegative at zero
-- statement:
--   If the real scale secant expression for fixed-grid occupation is nonnegative at positive discount, then it is also nonnegative at zero whenever its zero-discount scale difference is strictly positive.
-- source:
--   Kyprianou, Introductory Lectures on Fluctuations of Lévy Processes (2006), Chapter 8, Theorem 8.12 (zero-discount supporting result).

import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D
import Mathlib.Analysis.Complex.Basic

open MeasureTheory Set Filter Topology Kyprianou.Ch08
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch08.StageB.sourceSupImpulseCDFNonnegAtZeroV1 (ψ : ℝ → ℝ) (W : ℝ → ℝ → ℝ)
    (hW : Kyprianou.Ch08.StageB.HasSourceScaleFamily ψ W)
    (x a d y : ℝ) (hxa : x ≤ a) (ha : 0 ≤ a) (hy : 0 ≤ y) (hd : 0 < d)
    (hStep : W 0 a < W 0 (a+d)) :
    let J := fun q z : ℝ => ∫ t in (0:ℝ)..z, W q t
    (∀ q : ℝ, 0 < q → W q a < W q (a+d) →
      0 ≤ W q (a-x) * ((J q (y+d)-J q y)/(W q (a+d)-W q a)) -
        J q (max (y-x) 0)) →
    0 ≤ W 0 (a-x) * ((J 0 (y+d)-J 0 y)/(W 0 (a+d)-W 0 a)) -
      J 0 (max (y-x) 0) := by sorry
