-- Prove2me | Theorems.hex_8a.hex_f8.Thm_Renaud2019_Parisian_Bridges_m4CappedRecoveryGridStopping
-- name    : Renaud2019.Parisian.Bridges.m4CappedRecoveryGridStopping
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T02:22:58.331923+00:00
-- url     : https://prove2.me/theorems/8af84c2c-a3ec-5dee-a5a7-fc7c5fe05a28
-- title:
--   Capped recovery and delayed grid stopping times
-- statement:
--   Before the cap the event agrees with the original stopping event; after the cap it is the full set. Adding deterministic delay preserves stopping.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Mathlib.Probability.Process.Stopping
import Mathlib.Data.ENNReal.Basic
import Mathlib.Tactic

open MeasureTheory Set
open scoped NNReal ENNReal
noncomputable section
set_option autoImplicit false

/-- Cap the recovery time before forming finite grid nodes. The recovery
event remains measurable in the stopped history at every delayed node. -/

theorem Renaud2019.Parisian.Bridges.m4CappedRecoveryGridStopping {Ω : Type*} [mΩ : MeasurableSpace Ω] {𝓕 : Filtration ℝ≥0 mΩ}
    (T : Ω → ℝ≥0∞) (hT : IsStoppingTime 𝓕 (fun ω => (T ω : WithTop ℝ≥0)))
    (m u : ℝ≥0) :
    ∃ hU : IsStoppingTime 𝓕
      (fun ω => (((min (T ω) (m:ℝ≥0∞)).toNNReal+u : ℝ≥0) : WithTop ℝ≥0)),
      MeasurableSet[hU.measurableSpace] {ω | T ω ≤ (m:ℝ≥0∞)} := by sorry
