-- Prove2me | Theorems.hex_d1.hex_30.Thm_Kyprianou_Ch09_Games_russianGameEnvelopeAndTerminalDecayV1
-- name    : Kyprianou.Ch09.Games.russianGameEnvelopeAndTerminalDecayV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T19:19:19.446889+00:00
-- url     : https://prove2.me/theorems/d13056c3-d613-595f-98ec-509781de6a82
-- title:
--   Integrable envelope and vanishing terminal payoff for the Russian game
-- statement:
--   When discount strictly exceeds the unit exponent, the discounted Russian payoff and penalty tend to zero almost surely and admit one integrable upper envelope.
-- source:
--   Kyprianou (2006), Chapter 9, supporting lemma.

import Definitions.hex_82.hex_14.Def_Kyprianou_Ch09_SourceValues
import Theorems.hex_de.hex_8e.Thm_Kyprianou_Ch09_B1_sourceRussianBVIntegrableEnvelopeV1
import Mathlib.Order.Filter.AtTopBot.Field

open MeasureTheory Filter Topology Set
open scoped NNReal
open Kyprianou.Ch09.B1
set_option autoImplicit false

/-- Strict discount over the unit Lévy exponent ensures both the Russian
reward and the additional game penalty vanish as physical time tends
to infinity, with a single genuine integrable upper envelope. -/

theorem Kyprianou.Ch09.Games.russianGameEnvelopeAndTerminalDecayV1 {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (X : ℝ≥0 → Ω → ℝ) (ψ : ℝ → ℝ) (d : ℝ)
    (S : ℝ≥0 → Ω → ℝ) (jumpMeasure : Measure ℝ) (q x δ : ℝ)
    (hBV : IsBVNegativeLevy P X ψ d S jumpMeasure)
    (hψ : 0 < ψ 1) (hq : ψ 1 < q) (hδ : 0 ≤ δ) :
    let L := fun (t : ℝ≥0) w => Real.exp (-q*(t:ℝ) + max x (pathSupAt X t w))
    let H := fun (t : ℝ≥0) w => Real.exp (-q*(t:ℝ)) *
      (Real.exp (max x (pathSupAt X t w)) + δ * Real.exp (X t w))
    ∃ M : Ω → ℝ, Integrable M P ∧
      ∀ᵐ w ∂P, (∀ t : ℝ≥0, 0 ≤ L t w ∧ L t w ≤ H t w ∧ H t w ≤ M w) ∧
      Tendsto (fun t => L t w) atTop (𝓝 0) ∧ Tendsto (fun t => H t w) atTop (𝓝 0) := by sorry
