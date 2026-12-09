-- Prove2me | Theorems.hex_a3.hex_4e.Thm_Renaud2019_Parisian_Bridges_killedGeneratorNegative
-- name    : Renaud2019.Parisian.Bridges.killedGeneratorNegative
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T23:47:07.947275+00:00
-- url     : https://prove2.me/theorems/a34e6b1c-ca8b-50d2-ae68-b1904da58a1d
-- title:
--   Parisian harmonicity below zero
-- statement:
--   A profile agreeing with a scalar multiple of the Laplace-root exponential on the negative half-line has zero Parisian killed generator at each strictly negative reserve.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic.Ring
import Theorems.hex_e6.hex_51.Thm_AvramDividend_Classical_generator_exp_eq_psi
import Theorems.hex_9f.hex_96.Thm_AvramDividend_Classical_levy_generator_const_mul

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical
open Renaud2019.Parisian
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem Renaud2019.Parisian.Bridges.killedGeneratorNegative {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (L : SpectrallyNegativeLevy P 𝓕) (f : ℝ → ℝ) (p q θ k : ℝ)
    (hψ : L.ψ θ = p + q)
    (hneg : ∀ y < 0, f y = k * Real.exp (θ * y))
    (x : ℝ) (hx : x < 0) : killedGenerator L p q f x = 0 := by sorry
