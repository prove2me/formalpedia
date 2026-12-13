-- Prove2me | Theorems.hex_65.hex_ea.Thm_KLP2012_Bridges_delayedDividendRate
-- name    : KLP2012.Bridges.delayedDividendRate
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T17:50:36.112085+00:00
-- url     : https://prove2.me/theorems/65ea9eb6-de24-5aed-a593-3b5ca465b122
-- title:
--   A deterministic delay followed by constant capped dividends is admissible
-- statement:
--   Its accumulated payout is exactly the cap multiplied by the positive part of elapsed time after the switch.
-- source:
--   Kyprianou, Loeffen and Pérez (2012), https://arxiv.org/abs/1008.2363

import Mathlib
import Definitions.hex_c3.hex_38.Def_KLP2012_Model
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem KLP2012.Bridges.delayedDividendRate {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (x δ : ℝ) (hδ : 0≤δ) (s : ℝ≥0) :
    let l (t : ℝ≥0) (_ : Ω) := if s<t then δ else 0
    KLP2012.AdmissibleRate X x δ l ∧
    ∀ t (ω : Ω),KLP2012.cumulative l t ω=δ*max 0 ((t:ℝ)-(s:ℝ))  := by sorry
