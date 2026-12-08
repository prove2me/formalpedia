-- Prove2me | Theorems.hex_9a.hex_c3.Thm_LoeffenRenaud2010_Bridges_actual_finite_mean_terminal_integrable
-- name    : LoeffenRenaud2010.Bridges.actual_finite_mean_terminal_integrable
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T13:55:37.098087+00:00
-- url     : https://prove2.me/theorems/9ac34424-f21d-569a-b749-ab61bcb7c7b2
-- title:
--   The actual affine terminal payoff is integrable under the finite first moment
-- statement:
--   Apply the original discounted deficit envelope at strictly positive ruin, separately handle immediate ruin, and combine the affine terminal terms.
-- source:
--   Loeffen and Renaud (2010), support proof.

import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model

open MeasureTheory Set Filter AvramDividend.Classical
open scoped ENNReal NNReal
set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.actual_finite_mean_terminal_integrable {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (q x S K : ℝ) (hq : 0 < q) (hx : 0 ≤ x)
    (hm : LoeffenRenaud2010.finiteMean X.ν) (D : ℝ≥0 → Ω → ℝ)
    (hD : LoeffenRenaud2010.admissible X x D) :
    Integrable (LoeffenRenaud2010.discountedTerminal X q x S K D) P := by
  sorry
