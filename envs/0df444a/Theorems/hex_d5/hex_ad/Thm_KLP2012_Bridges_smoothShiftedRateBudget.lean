-- Prove2me | Theorems.hex_d5.hex_ad.Thm_KLP2012_Bridges_smoothShiftedRateBudget
-- name    : KLP2012.Bridges.smoothShiftedRateBudget
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T17:28:30.368362+00:00
-- url     : https://prove2.me/theorems/d5ad032b-ab28-5b44-8222-fbbb1a687666
-- title:
--   Smooth discounted budget for a shifted bounded-rate control
-- statement:
--   Run the same bounded rate as the original policy, but value the reserve from a positive initial shift. For a nonnegative bounded globally smooth function satisfying the rate HJB on nonnegative reserves, its shifted initial value dominates all original discounted cash before ruin. Localize to finite horizons and upper levels and use the adapted finite-grid budget; the positive initial shift keeps each pre-ruin state in the generator domain.
-- source:
--   Kyprianou, Loeffen and Pérez (2012), verification lemma appendix.

import Definitions.hex_c3.hex_38.Def_KLP2012_Model
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open KLP2012
open scoped NNReal ENNReal Topology BigOperators _root_.Classical
noncomputable section
set_option autoImplicit false

theorem KLP2012.Bridges.smoothShiftedRateBudget
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (q δ x ε : ℝ) (hq : 0<q) (hδ : 0≤δ) (hx : 0≤x) (hε : 0<ε)
    (l : ℝ≥0 → Ω → ℝ) (hl : AdmissibleRate X x δ l)
    (g : ℝ → ℝ) (hg : ContDiff ℝ 2 g)
    (a M : ℝ) (ha : 0<a) (hg0 : ∀ y≤-a,g y=0)
    (hM : ∀ y,0≤g y ∧ g y≤M)
    (hHJB : ∀ y≥0,∀ r∈Icc (0:ℝ) δ,
      X.generator g y-q*g y-r*deriv g y+r≤0) :
    strategyValue X q x δ l≤g (x+ε) := by sorry
