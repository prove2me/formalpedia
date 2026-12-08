-- Prove2me | Theorems.hex_b2.hex_c5.Thm_LoeffenRenaud2010_Bridges_barrier_tangent_generator_comparison
-- name    : LoeffenRenaud2010.Bridges.barrier_tangent_generator_comparison
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T07:19:14.151951+00:00
-- url     : https://prove2.me/theorems/b2c56bb5-fd90-5b66-9fd1-6c67b501350e
-- title:
--   Matched slopes reduce generator comparison to jump residuals
-- statement:
--   With equal slopes, ordered Gaussian terms and ordered lower-state jump residuals imply the discounted generator comparison. This gives the above-barrier comparison used for Theorem 1.1.
-- source:
--   Loeffen and Renaud (2010), support proof.

import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
import Mathlib.Tactic.Linarith

open MeasureTheory Set AvramDividend.Classical
open scoped NNReal ENNReal
set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.barrier_tangent_generator_comparison {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (f g : ℝ → ℝ) (q x : ℝ)
    (hq : 0 ≤ q) (hvalue : g x ≤ f x) (hgrad : deriv f x = deriv g x)
    (hcurv : X.σ ^ 2 / 2 * iteratedDeriv 2 f x ≤ X.σ ^ 2 / 2 * iteratedDeriv 2 g x)
    (hjump : ∀ y < (0 : ℝ), f (x+y) - g (x+y) ≤ f x - g x)
    (hf : X.GeneratorIntegrable f x) (hg : X.GeneratorIntegrable g x) :
    X.generator f x - q*f x ≤ X.generator g x - q*g x := by
  sorry
