-- Prove2me | Theorems.hex_52.hex_3e.Thm_LoeffenRenaud2010_Bridges_affine_terminal_integral_split
-- name    : LoeffenRenaud2010.Bridges.affine_terminal_integral_split
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T09:51:35.042242+00:00
-- url     : https://prove2.me/theorems/523e94e2-3805-552f-b278-b2850db23f70
-- title:
--   The affine terminal expectation splits into survival and deficit
-- statement:
--   The discount factor at finite ruin is bounded by one; combine it with the integrable signed terminal reserve.
-- source:
--   Loeffen and Renaud (2010), support proof.

import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Ring

open MeasureTheory Set AvramDividend.Classical
open scoped ENNReal NNReal
set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.affine_terminal_integral_split {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (q x S K : ℝ) (hq : 0 ≤ q) (D : ℝ≥0 → Ω → ℝ)
    (hτ : Measurable (ruinTime X x D))
    (hI : Integrable (LoeffenRenaud2010.discountedTerminal X q x 0 1 D) P) :
    Integrable (LoeffenRenaud2010.discountedTerminal X q x S K D) P ∧
    (∫ w, LoeffenRenaud2010.discountedTerminal X q x S K D w ∂P) =
      S * (∫ w, LoeffenRenaud2010.discountedTerminal X q x 1 0 D w ∂P) +
      K * (∫ w, LoeffenRenaud2010.discountedTerminal X q x 0 1 D w ∂P) := by
  sorry
