-- Prove2me | Theorems.hex_a9.hex_f2.Thm_KLP2012_Bridges_localSmoothRateBudget
-- name    : KLP2012.Bridges.localSmoothRateBudget
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T17:50:10.640044+00:00
-- url     : https://prove2.me/theorems/a9f2ac9e-b0a3-57cf-a102-71673beac3b9
-- title:
--   Smooth local verification budget for arbitrary admissible bounded-rate policies
-- statement:
--   Combine the exact Lévy semigroup and generator on a compact reserve band with the finite-grid controlled cash bound. Right continuity makes the controlled remainder and mesh discount loss vanish.
-- source:
--   Kyprianou, Loeffen and Pérez (2012), https://arxiv.org/abs/1008.2363

import Mathlib
import Definitions.hex_c3.hex_38.Def_KLP2012_Model
import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical KLP2012 Noba2018.Periodic
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000

theorem KLP2012.Bridges.localSmoothRateBudget {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (x δ q : ℝ) (hδ : 0 ≤ δ) (hq : 0 ≤ q)
    (l : ℝ≥0 → Ω → ℝ) (hl : AdmissibleRate X x δ l)
    (U : ℝ≥0 → Ω → ℝ) (hU : U=KLP2012.riskProcess X x l)
    (hUm : Measurable (Function.uncurry U))
    (H : ℝ≥0) (hH : 0 < H) (θ : Ω → ℝ≥0) (hθ : Measurable θ)
    (hT : ∀ ω,θ ω ≤ H) (hAct : ∀ s : ℝ≥0,MeasurableSet[𝓕 s] {ω | s < θ ω})
    (R a B : ℝ) (hR : 0 ≤ R) (ha : 0 < a)
    (hBand : ∀ ω s, s < θ ω → U s ω∈Icc (0:ℝ) R)
    (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f) (hcf : HasCompactSupport f)
    (hf0 : ∀ y,0 ≤ f y) (hBF : ∀ y,‖f y‖≤B) (hfZ : ∀ y≤-a,f y=0)
    (hHJB : ∀ y∈Icc (0:ℝ) R, ∀ r∈Icc (0:ℝ) δ,
      discountedGenerator X q f y+r*(1-deriv f y) ≤ 0)
    (hCashI : Integrable (fun ω=>∫ t in (0:ℝ)..(θ ω:ℝ),
      Real.exp (-q*t)*l t.toNNReal ω) P) :
    (∫ ω,∫ t in (0:ℝ)..(θ ω:ℝ),Real.exp (-q*t)*l t.toNNReal ω ∂volume ∂P) ≤ f x  := by sorry
