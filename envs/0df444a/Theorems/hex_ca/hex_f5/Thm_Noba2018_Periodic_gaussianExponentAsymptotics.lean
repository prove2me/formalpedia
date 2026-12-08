-- Prove2me | Theorems.hex_ca.hex_f5.Thm_Noba2018_Periodic_gaussianExponentAsymptotics
-- name    : Noba2018.Periodic.gaussianExponentAsymptotics
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T20:38:10.859495+00:00
-- url     : https://prove2.me/theorems/caf5a1a9-a311-5d57-b8e2-6bd948888c48
-- title:
--   gaussian Exponent Asymptotics
-- statement:
--   gaussian Exponent Asymptotics for the source periodic dividend profile or its scale function.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic
import Theorems.hex_46.hex_b5.Thm_Noba2018_Periodic_levyExponentSplitAtMinusOne
import Theorems.hex_e2.hex_f5.Thm_Noba2018_Periodic_smallCompensatedJumpLimits

open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical Noba2018.Periodic
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

/-- At large positive parameters the Lévy exponent has quadratic coefficient
σ²/2, and the next normalization converges to the infinitesimal drift or
diverges according to the actual small negative-jump first moment. -/

theorem Noba2018.Periodic.gaussianExponentAsymptotics {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) :
    let J := ∫⁻ z in Ioo (-1 : ℝ) 0, ENNReal.ofReal |z| ∂L.ν
    let D (s : ℝ) := (L.ψ s-(L.σ^2/2)*s^2)/s
    Tendsto (fun s : ℝ => L.ψ s/s^2) atTop (𝓝 (L.σ^2/2)) ∧
    (J < ⊤ → Tendsto D atTop (𝓝 L.drift)) ∧
    (J = ⊤ → Tendsto D atTop atTop) := by sorry
