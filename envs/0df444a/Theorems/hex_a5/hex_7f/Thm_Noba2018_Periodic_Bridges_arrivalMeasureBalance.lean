-- Prove2me | Theorems.hex_a5.hex_7f.Thm_Noba2018_Periodic_Bridges_arrivalMeasureBalance
-- name    : Noba2018.Periodic.Bridges.arrivalMeasureBalance
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T18:23:02.759574+00:00
-- url     : https://prove2.me/theorems/a57f0c5a-d33f-5eb2-b62d-73cdf6766359
-- title:
--   Periodic first-arrival Bellman identity from the nonnegative kernel
-- statement:
--   Turn the checked real Bellman integral into the nonnegative expected cash-plus-continuation integral against the first-arrival measure.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Tactic
open MeasureTheory Set Filter AvramDividend.Classical Noba2018.Periodic
open scoped ENNReal NNReal
set_option autoImplicit false
noncomputable section

theorem Noba2018.Periodic.Bridges.arrivalMeasureBalance {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (q r : ℝ) (hr : 0 < r) (W V : ℝ → ℝ)
    (b x : ℝ) (hb : 0 ≤ b) (hθ : 0 < phi L (q+r)) (hg : 0 < g L q r W b)
    (hW : Monotone W) (hWnon : ∀ t ≥ 0, 0 ≤ W t)
    (hV : Measurable V) (K : Measure ℝ)
    (hBelow : ∀ z ≤ b, profile L q r W V b z = r*W z/(phi L (q+r)*g L q r W b))
    (hDen : K = ENNReal.ofReal r • (volume.restrict (Ici 0)).withDensity
      (fun y : ℝ => ENNReal.ofReal (Real.exp (-(phi L (q+r))*y)*V x - V (x-y))))
    (hNon : ∀ y ≥ 0, 0 ≤ Real.exp (-(phi L (q+r))*y)*V x - V (x-y))
    (hBal : let θ := phi L (q+r)
      let A := r/(θ*g L q r W b)
      let f := fun y : ℝ => A*W (min b y)+max 0 (y-b)
      let d := fun y : ℝ => Real.exp (-θ*y)*V x - V (x-y)
      IntegrableOn (fun y => d y*f y) (Ici 0) ∧
        r*(∫ y in Ici (0:ℝ), d y*f y) = profile L q r W V b x) :
    0 ≤ profile L q r W V b x ∧
      ENNReal.ofReal (profile L q r W V b x) =
        ∫⁻ y, ENNReal.ofReal (max 0 (y-b)) + ENNReal.ofReal (profile L q r W V b (min b y)) ∂K := by sorry
