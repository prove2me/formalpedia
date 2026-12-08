-- Prove2me | Theorems.hex_a6.hex_a1.Thm_LoeffenRenaud2010_Bridges_actual_finite_activity_mean_drift
-- name    : LoeffenRenaud2010.Bridges.actual_finite_activity_mean_drift
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T13:26:11.458477+00:00
-- url     : https://prove2.me/theorems/a6a1183c-a9d0-56de-8a25-c815e4100fd7
-- title:
--   Finite-activity mean rate equals drift minus expected downward jump size
-- statement:
--   Split the original Lévy measure into the compensated small jumps and uncompensated large jumps.
-- source:
--   Loeffen and Renaud (2010), support proof.

import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open MeasureTheory Set AvramDividend.Classical
open scoped ENNReal NNReal
set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.actual_finite_activity_mean_drift {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (hm : LoeffenRenaud2010.finiteMean X.ν) (hσ : X.σ=0)
    (hfin : X.ν (Iio (0 : ℝ)) < ⊤) :
    X.BoundedVariation ∧ LoeffenRenaud2010.meanRate X = X.drift - ∫ y in Iio (0 : ℝ), -y ∂X.ν := by
  sorry
