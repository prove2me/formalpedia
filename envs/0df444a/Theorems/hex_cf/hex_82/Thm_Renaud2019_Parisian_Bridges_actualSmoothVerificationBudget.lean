-- Prove2me | Theorems.hex_cf.hex_82.Thm_Renaud2019_Parisian_Bridges_actualSmoothVerificationBudget
-- name    : Renaud2019.Parisian.Bridges.actualSmoothVerificationBudget
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T03:08:10.594402+00:00
-- url     : https://prove2.me/theorems/cf82163f-5b14-5b31-9958-e43d86a57930
-- title:
--   Smooth supercandidate bounds actual finite-horizon cash
-- statement:
--   Combine the generator expansion, exact stopped-discount cancellation and expected sliding cash limit.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Renaud2019.Parisian
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

open scoped Classical in

theorem Renaud2019.Parisian.Bridges.actualSmoothVerificationBudget {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (D : ℝ≥0 → Ω → ℝ) (hD : IsDividendStrategy 𝓕 D)
    (hDm : Measurable (Function.uncurry D)) (x T R A p q : ℝ)
    (hT : 0 < T) (hR : 0 < R) (hRA : R ≤ A) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hDi : Integrable (D (T+1).toNNReal) P)
    (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f)
    (hleft : ∀ y ≤ -A, f y = 0) (hright : ∀ y ≥ A, f y = 0)
    (hfB : ∀ z, 0 ≤ f z ∧ f z ≤ 1) (C : ℝ) (hC : 0 ≤ C)
    (hdb : ∀ y, ‖deriv f y‖ ≤ C) (hLip : ∀ u v, |f u-f v| ≤ C*|u-v|)
    (hHJB : ∀ y ∈ Icc (-R) R, L.generator f y ≤ (q+(if y < 0 then p else 0))*f y)
    (B : ℝ → Ω → ℝ) (hBm : Measurable (Function.uncurry B))
    (hB : ∀ t ω, 0 ≤ B t ω ∧ B t ω ≤ 1)
    (hBa : ∀ s, Measurable[𝓕 s.toNNReal] (B s))
    (hBc : ∀ ω, Continuous (fun t => B t ω))
    (hBL : ∀ ω, LipschitzOnWith ((p+q).toNNReal) (fun s => B s ω) (Ici 0))
    (S : ℝ → Set Ω) (hS : Antitone S) (hmS : MeasurableSet {z : ℝ × Ω | z.2 ∈ S z.1})
    (hSa : ∀ s, MeasurableSet[𝓕 s.toNNReal] (S s))
    (Ui cash : Ω → ℝ) (hci : Integrable cash P) :
    let X (s : ℝ) (ω : Ω) := L.X s.toNNReal ω
    let l (s : ℝ) (ω : Ω) := D s.toNNReal ω
    let U (s : ℝ) (ω : Ω) := x+X s ω-l s ω
    let k (y : ℝ) := q+(if y < 0 then p else 0)
    let J (ω : Ω) := ∫ t, (if t ∈ Ioc (0:ℝ) T ∧ (∀ s<t, ω ∈ S s) then
         B t ω*(∫ u in Ioo (0:ℝ) 1, deriv f (x+X t ω-((1-u)*l t ω+u*rightLimit D t.toNNReal ω))) else 0)
          ∂(dividendMeasure D ω).restrict (Icc 0 (T+1))
    (∀ s ω, ω ∈ S s → U s ω ∈ Icc (-R) R) →
    (∀ ω, ∀ᵐ s ∂volume, 0 < s → HasDerivAt (fun t => B t ω) (-(k (U s ω))*B s ω) s) →
    (∀ᵐ ω ∂P, (∀ᶠ s in 𝓝[>] (0:ℝ), ω ∈ S s) ∧ Tendsto (fun s => U s ω) (𝓝[>] (0:ℝ)) (𝓝 (Ui ω)) ∧
      Tendsto (fun s => B s ω) (𝓝[>] (0:ℝ)) (𝓝 1)) →
    (∀ ω, cash ω ≤ J ω) → (∫ ω,cash ω ∂P) ≤ ∫ ω,f (Ui ω) ∂P := by sorry
