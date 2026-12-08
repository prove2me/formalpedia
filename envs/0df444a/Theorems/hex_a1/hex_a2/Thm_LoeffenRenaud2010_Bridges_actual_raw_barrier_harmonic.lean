-- Prove2me | Theorems.hex_a1.hex_a2.Thm_LoeffenRenaud2010_Bridges_actual_raw_barrier_harmonic
-- name    : LoeffenRenaud2010.Bridges.actual_raw_barrier_harmonic
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T13:28:29.930324+00:00
-- url     : https://prove2.me/theorems/a1a2b4f9-490e-5b33-9c94-77bed4028988
-- title:
--   Every raw barrier continuation is harmonic
-- statement:
--   Use generator linearity and harmonicity of both the scale function and the affine base.
-- source:
--   Loeffen and Renaud (2010), support proof.

import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
import Mathlib.Analysis.Calculus.ContDiff.Operations

import Mathlib.Tactic.Linarith
open MeasureTheory Set AvramDividend.Classical
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.actual_raw_barrier_harmonic {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (q : ℝ) (W B : ℝ → ℝ)
    (hW1 : ContDiffOn ℝ 1 W (Ioi 0)) (hB2 : ContDiffOn ℝ 2 B (Ioi 0))
    (hW2 : X.σ ≠ 0 → ContDiffOn ℝ 2 W (Ioi 0))
    (hWi : ∀ x > 0, X.GeneratorIntegrable W x ∧ X.generator W x-q*W x=0)
    (hBi : ∀ x > 0, X.GeneratorIntegrable B x ∧ X.generator B x-q*B x=0) :
    ∀ c x, 0 < x →
      let g := fun t => B t+c*W t
      X.GeneratorIntegrable g x ∧ X.generator g x-q*g x=0 := by
  sorry
