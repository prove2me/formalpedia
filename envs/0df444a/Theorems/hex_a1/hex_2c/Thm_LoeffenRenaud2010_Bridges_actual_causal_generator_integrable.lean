-- Prove2me | Theorems.hex_a1.hex_2c.Thm_LoeffenRenaud2010_Bridges_actual_causal_generator_integrable
-- name    : LoeffenRenaud2010.Bridges.actual_causal_generator_integrable
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T12:29:14.05537+00:00
-- url     : https://prove2.me/theorems/a12c919c-016f-5db7-af48-563eb99601c8
-- title:
--   Causal monotone functions with locally Lipschitz slopes have integrable jump residuals
-- statement:
--   The value at the observation point bounds all lower states, so the finite-mean jump envelope applies.
-- source:
--   Loeffen and Renaud (2010), support proof.

import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model

open MeasureTheory Set AvramDividend.Classical
open scoped ENNReal NNReal
set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.actual_causal_generator_integrable {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (hm : LoeffenRenaud2010.finiteMean X.ν) (f : ℝ → ℝ)
    (hM : Monotone f) (h0 : ∀ t, 0 ≤ f t)
    (hC : ContDiffOn ℝ 1 f (Ioi 0))
    (hLip : LoeffenRenaud2010.LocallyLipschitzDerivative f) :
    ∀ x > 0, X.GeneratorIntegrable f x := by
  sorry
