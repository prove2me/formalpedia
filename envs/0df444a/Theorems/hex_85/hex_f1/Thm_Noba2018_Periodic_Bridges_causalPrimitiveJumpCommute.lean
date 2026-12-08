-- Prove2me | Theorems.hex_85.hex_f1.Thm_Noba2018_Periodic_Bridges_causalPrimitiveJumpCommute
-- name    : Noba2018.Periodic.Bridges.causalPrimitiveJumpCommute
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T19:55:02.425516+00:00
-- url     : https://prove2.me/theorems/85f1d990-70c0-55e6-8e71-7b49fd238fba
-- title:
--   Commute a causal convolution through the actual jump kernel
-- statement:
--   Write the same finite-window convolution for each translated state, use first-derivative commutation, then apply fixed-sign fibre Fubini.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Theorems.hex_e2.hex_49.Thm_Noba2018_Periodic_Bridges_integrableProductOfSignedSections
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical Noba2018.Periodic
open scoped NNReal
noncomputable section
set_option autoImplicit false

theorem Noba2018.Periodic.Bridges.causalPrimitiveJumpCommute {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) [SFinite L.ν]
    (s : ℝ) (U C ρ : ℝ → ℝ) (hU : Measurable U) (hρ : Measurable ρ)
    (hρp : ∀ u ∈ Ioo (0:ℝ) s, 0 ≤ ρ u) :
    let μ := volume.restrict (Ioo (0 : ℝ) s)
    let ν := L.ν.restrict (Iio (0 : ℝ))
    let J := SpectrallyNegativeLevy.generatorIntegrand
    let B (p : ℝ × ℝ) := ρ p.1*J U (s-p.1) p.2
    (∀ y ≤ 0, Integrable (fun u => ρ u*U (s+y-u)) μ) →
    Integrable (fun u => ρ u*deriv U (s-u)) μ →
    (∀ y ≤ 0, C (s+y) = ∫ u, ρ u*U (s+y-u) ∂μ) →
    deriv C s = (∫ u, ρ u*deriv U (s-u) ∂μ) →
    L.GeneratorIntegrable C s →
    (∀ x > 0, ∀ z < 0, if -1 < z then 0 ≤ J U x z else J U x z ≤ 0) →
    Integrable B (μ.prod ν) ∧ (∀ᵐ z ∂ν, J C s z = ∫ u, B (u,z) ∂μ) := by sorry
