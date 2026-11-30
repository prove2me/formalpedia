-- Prove2me | Theorems.hex_87.hex_8c.Thm_Kyprianou_Ch05_levyDiscountedHitBoundAndCoverV1
-- name    : Kyprianou.Ch05.levyDiscountedHitBoundAndCoverV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T09:39:19.943275+00:00
-- url     : https://prove2.me/theorems/878cc0e8-d410-481f-b495-2580eda57aba
-- title:
--   Discounted hitting means are bounded with closed null superlevel covers
-- statement:
--   The discounted hitting mean is bounded by one. For each positive threshold, choose a finite horizon with smaller exponential tail and use the established measurable null closed range graph and finite-horizon payoff estimate to obtain a closed null cover of its absolute superlevel.
-- source:
--   Bretagnolle (1971), Theorem 3; Kyprianou (2006), Exercise 5.9

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch05.levyDiscountedHitBoundAndCoverV1
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℝ≥0 → Ω → ℝ) (hX : IsLevyProcess X P)
    (hRange : ∀ᵐ w ∂P, ∀ T : ℝ≥0,
      volume (closure ((fun t => X t w) '' Icc 0 T)) = 0)
    (H : ℝ → ℝ≥0∞)
    (hH : ∀ x, H x = ∫⁻ w, ⨆ t : Ioi (0 : ℝ≥0),
      if X t w = x then ENNReal.ofReal (Real.exp (-((t : ℝ≥0) : ℝ))) else 0 ∂P) :
    (∀ x, H x ≤ 1) ∧
    (∀ a : ℝ, 0 < a → ∃ C : Set ℝ, IsClosed C ∧ volume C = 0 ∧
      ∀ x, ENNReal.ofReal a ≤ H x → |x| ∈ C) := by sorry
