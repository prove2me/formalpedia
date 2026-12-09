-- Prove2me | Theorems.hex_78.hex_13.Thm_LoeffenRenaud2010_Bridges_actual_liquidation_generator_bound
-- name    : LoeffenRenaud2010.Bridges.actual_liquidation_generator_bound
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T12:14:04.249204+00:00
-- url     : https://prove2.me/theorems/781397b5-dcfb-5bd9-a20a-d75e178b5c7d
-- title:
--   The affine liquidation payoff satisfies the generator inequality at the drift threshold
-- statement:
--   Split the positive-side slope from the affine ruin side, bound each uncorrected jump, and absorb the compensation term into the bounded-variation drift.
-- source:
--   Loeffen and Renaud (2010), support proof.

import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith

open MeasureTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal
set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.actual_liquidation_generator_bound {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (hσ : X.σ = 0)
    (hν : IntegrableOn (fun y : ℝ => y) (Iio 0) X.ν)
    (q S K : ℝ) (hq : 0 ≤ q) (hK : 0 ≤ K) (hK1 : K ≤ 1) (x : ℝ) (hx : 0 < x)
    (hbound : X.drift ≤ K*(∫ y in Iio (0 : ℝ), -y ∂X.ν) + S*q) :
    let f := fun u : ℝ => if 0 ≤ u then u+S else S+K*u
    X.GeneratorIntegrable f x ∧ deriv f x = 1 ∧ X.generator f x ≤ q*f x := by
  sorry
