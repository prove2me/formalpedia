-- Prove2me | Theorems.hex_5c.hex_78.Thm_LoeffenRenaud2010_Bridges_actual_clipped_generator_below
-- name    : LoeffenRenaud2010.Bridges.actual_clipped_generator_below
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T12:54:52.730174+00:00
-- url     : https://prove2.me/theorems/5c782c85-9116-505c-8395-8ae16eec9931
-- title:
--   Clipping at a minimum unit slope preserves the generator at and below the barrier
-- statement:
--   The negative jumps see only the retained branch. The first slopes match at the barrier, as do the second derivatives whenever there is diffusion.
-- source:
--   Loeffen and Renaud (2010), support proof.

import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

open MeasureTheory Set Filter AvramDividend.Classical
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.actual_clipped_generator_below {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (g : ℝ → ℝ) (b : ℝ) (hb : 0 < b)
    (htan : HasDerivAt g 1 b)
    (hD : ∀ t > 0, t < b → DifferentiableAt ℝ g t)
    (h2 : X.σ ≠ 0 → DifferentiableAt ℝ (deriv g) b)
    (hmin : ∀ᶠ t in 𝓝 b, 1 ≤ deriv g t) :
    let v := fun t => if t ≤ b then g t else t-b+g b
    ∀ x > 0, x ≤ b → X.GeneratorIntegrable g x →
      X.GeneratorIntegrable v x ∧ X.generator v x=X.generator g x := by
  sorry
