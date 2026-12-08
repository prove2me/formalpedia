-- Prove2me | Theorems.hex_51.hex_5d.Thm_LoeffenRenaud2010_Bridges_actual_scale_positive_derivative
-- name    : LoeffenRenaud2010.Bridges.actual_scale_positive_derivative
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T13:27:04.678047+00:00
-- url     : https://prove2.me/theorems/515dc50e-5168-548d-a86c-9a67d9626813
-- title:
--   The original scale derivative is strictly positive
-- statement:
--   Normalize by the positive Esscher root and compare fixed-width exit ratios.
-- source:
--   Loeffen and Renaud (2010), support proof.

import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model

open MeasureTheory Set AvramDividend.Classical
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.actual_scale_positive_derivative {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (hX : ¬ X.HasMonotonePaths) (q : ℝ) (hq : 0 < q)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (hm : LoeffenRenaud2010.finiteMean X.ν) (hC : ContDiffOn ℝ 1 W (Ioi 0)) :
    ∀ x > 0, 0 < deriv W x := by
  sorry
