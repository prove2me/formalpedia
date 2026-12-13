-- Prove2me | Theorems.hex_b7.hex_2b.Thm_KLP2012_Bridges_generatorOnLeftAgreement
-- name    : KLP2012.Bridges.generatorOnLeftAgreement
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T16:58:37.392387+00:00
-- url     : https://prove2.me/theorems/b72b9228-8b04-564d-acaf-68576066d775
-- title:
--   Spectrally negative generator depends only on values to the left
-- statement:
--   Unilateral derivative uniqueness identifies the jets at the right endpoint. Spectral negativity makes the entire jump contribution depend only on left values.
-- source:
--   Kyprianou, Loeffen and Pérez (2012), https://arxiv.org/abs/1008.2363

import Mathlib
import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
open MeasureTheory Set Filter AvramDividend.Classical Noba2018.Periodic
open scoped NNReal Topology
noncomputable section
set_option autoImplicit false

theorem KLP2012.Bridges.generatorOnLeftAgreement {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (q x : ℝ) (hx : 0<x) (f g : ℝ → ℝ)
    (h : EqOn f g (Iic x))
    (hf : DifferentiableOn ℝ f (Ioi 0)) (hg : DifferentiableOn ℝ g (Ioi 0))
    (hsecond : L.σ=0 ∨
      (DifferentiableAt ℝ (deriv f) x ∧ DifferentiableAt ℝ (deriv g) x)) :
    discountedGenerator L q f x = discountedGenerator L q g x  := by sorry
