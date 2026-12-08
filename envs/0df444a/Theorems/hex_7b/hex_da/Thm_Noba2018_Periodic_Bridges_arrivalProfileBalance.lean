-- Prove2me | Theorems.hex_7b.hex_da.Thm_Noba2018_Periodic_Bridges_arrivalProfileBalance
-- name    : Noba2018.Periodic.Bridges.arrivalProfileBalance
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T19:44:25.920669+00:00
-- url     : https://prove2.me/theorems/7bda14cd-4114-5ac2-89b9-44fa955c87fe
-- title:
--   Periodic profile satisfies the one-step reward balance
-- statement:
--   Periodic profile satisfies the one-step reward balance.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Mathlib.Tactic
import Theorems.hex_52.hex_de.Thm_Noba2018_Periodic_Bridges_arrivalFiniteConvolution
import Theorems.hex_6b.hex_65.Thm_Noba2018_Periodic_Bridges_arrivalCoefficientNormalizes
import Theorems.hex_90.hex_1f.Thm_Noba2018_Periodic_Bridges_arrivalCappedScaleMoment
import Theorems.hex_a5.hex_fc.Thm_Noba2018_Periodic_Bridges_arrivalLinearDiscountTail
open MeasureTheory Set AvramDividend.Classical Noba2018.Periodic
open scoped ENNReal NNReal
set_option autoImplicit false
noncomputable section

theorem Noba2018.Periodic.Bridges.arrivalProfileBalance {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (q r : ℝ) (hr : 0 < r)
    (W V : ℝ → ℝ) (hVneg : ∀ s < 0, V s = 0)
    (hW : ContinuousOn W (Ici 0)) (hV : ContinuousOn V (Ici 0))
    (hConv : ∀ x : ℝ, V x-W x = r*Noba2018.Periodic.convolution W V 0 x)
    (b x : ℝ) (hb : 0 ≤ b) (hx : 0 ≤ x)
    (hθ : 0 < phi L (q+r)) (hg : 0 < g L q r W b)
    (hExp : IntegrableOn (fun y : ℝ => Real.exp (-(phi L (q+r))*y)*W y) (Ioi 0))
    (hLap : (∫ y in Ioi (0:ℝ), Real.exp (-(phi L (q+r))*y)*W y) = r⁻¹)
    (hTail : Ztilt L q r W b =
      r*(∫ y in Ioi (0:ℝ), Real.exp (-(phi L (q+r))*y)*W (b+y))) :
    let θ := phi L (q+r)
    let A := r/(θ*g L q r W b)
    let f := fun y : ℝ => A*W (min b y)+max 0 (y-b)
    let d := fun y : ℝ => Real.exp (-θ*y)*V x - V (x-y)
    IntegrableOn (fun y => d y*f y) (Ici 0) ∧
      r*(∫ y in Ici (0:ℝ), d y*f y) = profile L q r W V b x := by sorry
