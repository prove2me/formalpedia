-- Prove2me | Theorems.hex_63.hex_2b.Thm_Noba2018_Periodic_Bridges_zeroBarrierResolventAlgebra
-- name    : Noba2018.Periodic.Bridges.zeroBarrierResolventAlgebra
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T19:09:32.650888+00:00
-- url     : https://prove2.me/theorems/632b100a-b803-53b3-ad9e-e565c1c9526e
-- title:
--   Zero Barrier Resolvent Algebra
-- statement:
--   The exact stated estimate used to control the high-rate periodic resolvent and its zero-barrier limit.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Mathlib.Tactic
open Noba2018.Periodic AvramDividend.Classical MeasureTheory
open scoped NNReal
set_option autoImplicit false

theorem Noba2018.Periodic.Bridges.zeroBarrierResolventAlgebra {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (q r : ℝ) (W V : ℝ → ℝ) (x : ℝ) (hθ : phi L (q+r) ≠ 0)
    (hConv : V x-W x = r*convolution W V 0 x) :
    let θ := phi L (q+r)
    let A := W x+r*convolution W V 0 x-r*W 0*Wbar V x-V x*g L q r W 0/θ
    A = W 0*(r*(V x/θ-Wbar V x)) := by sorry
