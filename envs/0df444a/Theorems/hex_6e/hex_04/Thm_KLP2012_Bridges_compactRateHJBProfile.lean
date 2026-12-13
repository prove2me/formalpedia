-- Prove2me | Theorems.hex_6e.hex_04.Thm_KLP2012_Bridges_compactRateHJBProfile
-- name    : KLP2012.Bridges.compactRateHJBProfile
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T17:29:22.080531+00:00
-- url     : https://prove2.me/theorems/6e042fa8-f4a7-5e74-956a-6e9b682b6611
-- title:
--   A smooth compact profile preserves the HJB on a bounded band
-- statement:
--   A smooth cutoff equals one throughout the band and at all contributing negative jump endpoints, with the original function zero sufficiently far below the band.
-- source:
--   Kyprianou, Loeffen and Pérez (2012), https://arxiv.org/abs/1008.2363

import Mathlib
import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
open MeasureTheory Set Filter AvramDividend.Classical Noba2018.Periodic
open scoped NNReal ENNReal Topology ContDiff
noncomputable section
set_option autoImplicit false

theorem KLP2012.Bridges.compactRateHJBProfile {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (q δ R a M : ℝ) (ha : 0<a) (hR : 0<R)
    (g : ℝ → ℝ) (hG : ContDiff ℝ 2 g)
    (h0 : ∀ x≤-a,g x=0) (hM : ∀ x,0≤g x ∧ g x≤M)
    (hH : ∀ x≥0,∀ r∈Icc (0:ℝ) δ,discountedGenerator X q g x-r*deriv g x+r≤0) :
    ∃ f : ℝ → ℝ, ContDiff ℝ 2 f ∧ HasCompactSupport f ∧
      (∀ x≤-a,f x=0) ∧ (∀ x,0≤f x ∧ f x≤M) ∧
      (∀ x≤R+1,f x=g x) ∧
      (∀ x∈Icc (0:ℝ) R,∀ r∈Icc (0:ℝ) δ,discountedGenerator X q f x-r*deriv f x+r≤0)  := by sorry
