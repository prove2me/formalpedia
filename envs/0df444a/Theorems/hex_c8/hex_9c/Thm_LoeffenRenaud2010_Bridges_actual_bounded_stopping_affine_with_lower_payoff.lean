-- Prove2me | Theorems.hex_c8.hex_9c.Thm_LoeffenRenaud2010_Bridges_actual_bounded_stopping_affine_with_lower_payoff
-- name    : LoeffenRenaud2010.Bridges.actual_bounded_stopping_affine_with_lower_payoff
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T15:17:49.294067+00:00
-- url     : https://prove2.me/theorems/c89c543d-80bb-5b4f-84c3-9732d3343a54
-- title:
--   Bounded stopped affine verification with any integrable terminal minorant
-- statement:
--   Use exponential polynomial approximation, stopped cash verification and the vanishing negative tail first moment.
-- source:
--   Loeffen and Renaud (2010), support proof.

import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators _root_.Classical
set_option autoImplicit false
set_option maxHeartbeats 600000

theorem LoeffenRenaud2010.Bridges.actual_bounded_stopping_affine_with_lower_payoff {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} [𝓕.IsRightContinuous]
    (X : SpectrallyNegativeLevy P 𝓕)
    (hcomplete : ∀ A : Set Ω, P A = 0 → MeasurableSet[𝓕 0] A)
    (q x B S K L : ℝ) (hq : 0 < q) (hx : 0 ≤ x) (hxB : x ≤ B)
    (hK : 0 ≤ K) (hL : 0 < L)
    (hm : IntegrableOn (fun y : ℝ => |y|) (Iic (-1:ℝ)) X.ν)
    (w : ℝ → ℝ) (hw : ContDiff ℝ 2 w) (hN : ∀ t ≤ -L, w t = S+K*t)
    (hH : ∀ t ∈ Icc 0 B, 1 ≤ deriv w t ∧ X.GeneratorIntegrable w t ∧ X.generator w t ≤ q*w t)
    (D : ℝ≥0 → Ω → ℝ) (hD : LoeffenRenaud2010.admissible X x D)
    (T : ℝ≥0) (hT : 0 < T) (σ : Ω → ℝ≥0)
    (hσ : IsStoppingTime 𝓕 (fun z => (σ z : WithTop ℝ≥0)))
    (hs : ∀ z, σ z ≤ T) (hsR : ∀ z, (σ z : ℝ≥0∞) ≤ ruinTime X x D z)
    (hPre : ∀ z t, t < σ z → x+X.X t z ≤ B)
    (R : Ω → ℝ) (hR : Integrable R P)
    (hLower : ∀ᵐ z ∂P, R z ≤ Real.exp (-q*(σ z:ℝ))*w
      (if σ z=0 then x-rightLimit D 0 z else riskProcess X x D (σ z) z)) :
    let Cash := fun z =>
      (∫⁻ t in paymentTimes (ruinTime X x D z) ∩
        {t | t < (σ z : ℝ) ∨ t = 0},
        ENNReal.ofReal (Real.exp (-(q*t))) ∂(dividendMeasure D z)).toReal
    Integrable Cash P ∧ (∫ z, Cash z ∂P)+(∫ z, R z ∂P) ≤ w x := by
  sorry
