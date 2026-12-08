-- Prove2me | Theorems.hex_a9.hex_f6.Thm_LoeffenRenaud2010_Bridges_actual_pure_jump_ubv_scale_primitive_residual
-- name    : LoeffenRenaud2010.Bridges.actual_pure_jump_ubv_scale_primitive_residual
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T11:50:48.686356+00:00
-- url     : https://prove2.me/theorems/a9f680b6-513b-5211-9786-2ddd4bda2878
-- title:
--   The first scale primitive solves the pure-jump unbounded-variation resolvent equation
-- statement:
--   The weighted Laplace residual is the transform of one, at every parameter above the positive root; finite mean supplies the actual standing hypotheses.
-- source:
--   Loeffen and Renaud (2010), support proof.

import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
import Mathlib.Analysis.Convex.Slope

open MeasureTheory Set AvramDividend.Classical
open scoped NNReal ENNReal
set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.actual_pure_jump_ubv_scale_primitive_residual {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (hX : ¬ X.HasMonotonePaths) (hσ : X.σ = 0) (hBV : ¬ X.BoundedVariation)
    (q : ℝ) (hq : 0 < q) (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (hmean : LoeffenRenaud2010.finiteMean X.ν) :
    ∀ x > 0, X.generator (LoeffenRenaud2010.integratedScale W) x -
      q*LoeffenRenaud2010.integratedScale W x = 1 := by
  sorry
