-- Prove2me | Theorems.hex_c4.hex_50.Thm_Kyprianou_Ch08_StageB_ou_H_martingale_from_initial_mgf
-- name    : Kyprianou.Ch08.StageB.ou_H_martingale_from_initial_mgf
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T12:58:38.958767+00:00
-- url     : https://prove2.me/theorems/c4509bf0-f99f-5fba-a83a-3b00e7a5f408
-- title:
--   Discounted OU H martingale from finite initial weight and conditional moments
-- statement:
--   For an adapted real process with a deterministic initial state of finite H weight and the OU eventwise transition moment identity, integrability of the positive exponential moments implies the exact continuous-time discounted H martingale.
-- source:
--   Kyprianou, Introductory Lectures on Fluctuations of Lévy Processes (2006), Chapter 8, Theorem 8.12 (zero-discount supporting result).

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Martingale.Basic

open MeasureTheory Set Filter
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch08.StageB.ou_H_martingale_from_initial_mgf {Ω : Type} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 mΩ) (Y : ℝ≥0 → Ω → ℝ) (y : ℝ)
    (hY : ∀ t, @Measurable Ω ℝ (F t) inferInstance (Y t))
    (h0 : ∀ᵐ w ∂P, Y 0 w = y)
    (A : ℝ → ℝ) (hA : Measurable A) (r ν : ℝ)
    (hIy : IntegrableOn (fun u : ℝ => Real.exp (u*y-A u)*u^(ν-1)) (Ioi 0))
    (hMGFI : ∀ (t : ℝ≥0) (v : ℝ), 0 < v → Integrable (fun w => Real.exp (v*Y t w)) P)
    (hCond : ∀ (s t : ℝ≥0), s ≤ t →
      ∀ (B : Set Ω), @MeasurableSet Ω (F s) B →
      ∀ v : ℝ, 0 < v →
        let c := Real.exp (-r*((t:ℝ)-(s:ℝ)))
        (∫ w in B, Real.exp (v*Y t w) ∂P) =
          Real.exp (A v-A (c*v)) * ∫ w in B, Real.exp ((c*v)*Y s w) ∂P) :
    Martingale (fun (t : ℝ≥0) w => Real.exp (-(r*ν)*(t:ℝ)) *
      (∫ v in Ioi (0 : ℝ), Real.exp (v*Y t w-A v)*v^(ν-1) ∂volume)) F P := by sorry
