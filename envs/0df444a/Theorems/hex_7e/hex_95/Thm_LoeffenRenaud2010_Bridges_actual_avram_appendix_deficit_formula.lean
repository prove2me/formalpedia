-- Prove2me | Theorems.hex_7e.hex_95.Thm_LoeffenRenaud2010_Bridges_actual_avram_appendix_deficit_formula
-- name    : LoeffenRenaud2010.Bridges.actual_avram_appendix_deficit_formula
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T08:52:11.280684+00:00
-- url     : https://prove2.me/theorems/7e9573c7-dd99-5486-80fe-ea87715eff95
-- title:
--   Discounted deficit at ruin in the original Avram law
-- statement:
--   Combine the actual stopped exit transform, the derivative of the finite-mean exponent and the compact-interval scale integrals. Finite expected deficit is established separately.
-- source:
--   Loeffen and Renaud (2010), support for Lemma 2.2.

import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
import Definitions.hex_95.hex_bf.Def_Kyprianou_Ch08_StageCFoundation_C

open MeasureTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal
set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.actual_avram_appendix_deficit_formula {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (q φ : ℝ) (hq : 0 < q) (hφ : 0 < φ)
    (hroot : IsGreatest {r : ℝ | 0 ≤ r ∧ X.ψ r = q} φ)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (hmean : LoeffenRenaud2010.finiteMean X.ν) (x : ℝ) (hx : 0 ≤ x)
    (hI : Integrable (LoeffenRenaud2010.discountedTerminal X q x 0 1 (fun _ _ => 0)) P) :
    (∫ w, LoeffenRenaud2010.discountedTerminal X q x 0 1 (fun _ _ => 0) w ∂P) =
      x - LoeffenRenaud2010.meanRate X * LoeffenRenaud2010.integratedScale W x +
        q * (∫ z in (0 : ℝ)..x, LoeffenRenaud2010.integratedScale W z) -
        (q-φ*LoeffenRenaud2010.meanRate X)/φ^2 * W x := by
  sorry
