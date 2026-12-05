-- Prove2me | Theorems.hex_bb.hex_38.Thm_Kyprianou_Ch08_StageB_local_integrability_of_split_negative_levy_exponent
-- name    : Kyprianou.Ch08.StageB.local_integrability_of_split_negative_levy_exponent
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T12:41:45.360026+00:00
-- url     : https://prove2.me/theorems/bb38e430-ac44-5912-bb45-43f85d843329
-- title:
--   Local integrability of a split spectrally negative Lévy exponent quotient
-- statement:
--   A Lévy exponent given by the split drift, Gaussian, compensated small-jump and uncompensated large-jump expression has a locally interval-integrable quotient psi(v)/v if the small reflected jump measure has a second moment and the finite large reflected jump measure has a logarithmic moment.
-- source:
--   Kyprianou, Introductory Lectures on Fluctuations of Lévy Processes (2006), Chapter 8, Theorem 8.12 (zero-discount supporting result).

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

open MeasureTheory Set Filter
set_option autoImplicit false

theorem Kyprianou.Ch08.StageB.local_integrability_of_split_negative_levy_exponent (ψ : ℝ → ℝ) (d s : ℝ)
    (Jsmall Jlarge : Measure ℝ) [SigmaFinite Jsmall] [IsFiniteMeasure Jlarge]
    (hSmall : ∀ᵐ b ∂Jsmall, 0 ≤ b) (hSq : Integrable (fun b : ℝ => b^2) Jsmall)
    (hLarge : ∀ᵐ b ∂Jlarge, 1 ≤ b) (hLog : Integrable Real.log Jlarge)
    (hψ : ∀ v : ℝ, 0 < v → ψ v =
      d*v + s*v^2 + (∫ b, Real.exp (-b*v)-1+b*v ∂Jsmall) -
        ∫ b, 1-Real.exp (-b*v) ∂Jlarge) :
    ∀ u : ℝ, 0 < u → IntervalIntegrable (fun v => ψ v/v) volume 0 u := by sorry
