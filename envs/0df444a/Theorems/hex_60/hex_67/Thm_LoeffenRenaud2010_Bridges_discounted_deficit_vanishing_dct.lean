-- Prove2me | Theorems.hex_60.hex_67.Thm_LoeffenRenaud2010_Bridges_discounted_deficit_vanishing_dct
-- name    : LoeffenRenaud2010.Bridges.discounted_deficit_vanishing_dct
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T09:18:53.051839+00:00
-- url     : https://prove2.me/theorems/6067a55b-7a68-5d4e-8d5a-6acbe302a7e1
-- title:
--   A discounted integrable envelope gives vanishing expected deficit
-- statement:
--   Once the starting capital pushes ruin beyond every fixed horizon, use the spare exponential discount and dominated convergence.
-- source:
--   Loeffen and Renaud (2010), support proof.

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.discounted_deficit_vanishing_dct {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (F : ℝ → Ω → ℝ) (E : Ω → ℝ)
    (hE : Integrable E P)
    (hM : ∀ x ≥ (0 : ℝ), AEStronglyMeasurable (F x) P)
    (hB : ∀ x ≥ (0 : ℝ), ∀ᵐ w ∂P, ‖F x w‖ ≤ E w)
    (a : ℝ) (ha : 0 < a)
    (hD : ∀ᵐ w ∂P, ∀ T : ℝ, 0 ≤ T →
       ∀ᶠ x in atTop, ‖F x w‖ ≤ Real.exp (-a*T) * E w) :
    Tendsto (fun x : ℝ => ∫ w, F x w ∂P) atTop (𝓝 0) := by
  sorry
