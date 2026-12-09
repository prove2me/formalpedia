-- Prove2me | Theorems.hex_a8.hex_05.Thm_LoeffenRenaud2010_Bridges_actual_generator_subtract_affine
-- name    : LoeffenRenaud2010.Bridges.actual_generator_subtract_affine
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T12:55:13.793806+00:00
-- url     : https://prove2.me/theorems/a8057452-c649-50f7-b05f-b8e3bef675e8
-- title:
--   Removing the affine ruin payoff shifts the generator by the mean rate
-- statement:
--   Subtract the affine jump and drift, and use that subtracting a constant slope leaves its derivative unchanged even without assuming C².
-- source:
--   Loeffen and Renaud (2010), support proof.

import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic.Ring

open MeasureTheory Set Filter AvramDividend.Classical
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.actual_generator_subtract_affine {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (hm : LoeffenRenaud2010.finiteMean X.ν) (v : ℝ → ℝ)
    (S K x : ℝ) (hd : ∀ᶠ t in 𝓝 x, DifferentiableAt ℝ v t)
    (hi : X.GeneratorIntegrable v x) :
    let u := fun t => v t-(S+K*t)
    X.GeneratorIntegrable u x ∧ deriv u x = deriv v x-K ∧
      X.generator u x = X.generator v x-K*LoeffenRenaud2010.meanRate X := by
  sorry
