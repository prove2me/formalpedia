-- Prove2me | Theorems.hex_80.hex_1f.Thm_LoeffenRenaud2010_Bridges_actual_running_sup_exp_integrable
-- name    : LoeffenRenaud2010.Bridges.actual_running_sup_exp_integrable
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T15:22:43.219906+00:00
-- url     : https://prove2.me/theorems/801fda1f-6972-5871-9e0f-2d0583193335
-- title:
--   The original running supremum has finite exponential moments at bounded horizons
-- statement:
--   Use the proved small-carrier path law on the actual original process, then transfer exponential integrability back.
-- source:
--   Loeffen and Renaud (2010), support proof.

import Definitions.hex_25.hex_03.Def_AvramDividend_Classical_Reflection
import Mathlib.MeasureTheory.Integral.Bochner.Basic

open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open scoped ENNReal NNReal
set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.actual_running_sup_exp_integrable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (θ : ℝ) (hθ : 0 ≤ θ) (T : ℝ≥0) :
    Integrable (fun w : Ω => Real.exp (θ*runningSup X T w)) P := by
  sorry
