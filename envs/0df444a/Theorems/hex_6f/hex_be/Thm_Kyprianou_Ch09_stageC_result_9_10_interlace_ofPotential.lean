-- Prove2me | Theorems.hex_6f.hex_be.Thm_Kyprianou_Ch09_stageC_result_9_10_interlace_ofPotential
-- name    : Kyprianou.Ch09.stageC_result_9_10_interlace_ofPotential
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-05T06:56:43.044999+00:00
-- url     : https://prove2.me/theorems/6fbe6cd1-9e7e-5767-a63e-f07070df47b3
-- title:
--   Result 9.10, Tier-1 consumer C2: interlacing from the potential data
-- statement:
--   Consumer C2 of the Tier-1 build behind Theorem 9.10 of Kyprianou (2006), Chapter 9: the Tier-1 re-foundation of the Proved consumer `interlace_ofBernstein`, whose hypothesis was the dead factorial interface $hBern$. In the full source-model context with the Tier-1 bundle in place of $hBern$ (the form concluded by the Tier-1 discharge lemma), the interlacing implication $(Q_n)(t) > 0 \Rightarrow (Q_{n-1})(t) > 0$ for $t \ge 0$ follows from the sign node S applied at $Y = \bar X_e$ (the nonnegativity input is node L8) and the pure implication L7. The potential measure $U$ is carried for wiring compatibility and is not used.
-- source:
--   Kyprianou (2006), Chapter 9, Theorem 9.10 context; Tier-1 consumer build (nodes of DESIGN.md §6) in the WORMHOLE/MDL v1.1 reassembly of stageC_result_9_10, 2026-12-05.

import Mathlib
import Definitions.hex_b8.hex_ca.Def_Kyprianou_Ch09_SourceAppell
import Definitions.hex_89.hex_45.Def_levy_foundations_isLevyProcess
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal

namespace Kyprianou.Ch09

theorem stageC_result_9_10_interlace_ofPotential :
  ∀ {Ω E : Type} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (ν : Measure E) [IsProbabilityMeasure ν]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (X : ℝ≥0 → Ω → ℝ) (e : E → WithTop ℝ≥0)
    (jumpMeasure : Measure ℝ) (q : ℝ) (n : ℕ)
    (Q : ℕ → Polynomial ℝ)
    (hX : B1.SourceModel P X F)
    (hJump : B1.IsJumpMeasureFor P X jumpMeasure)
    (hn : 1 ≤ n) (hq : 0 < q)
    (hmoment : B1.PositiveJumpMoment jumpMeasure n)
    (hExp : B1.ExponentialHorizon ν q e)
    (hQ : B1.AppellPolynomialFamily (P.prod ν)
      (B1.expMaximum X e) n Q)
    (hBern' : ∃ (a0 d0 : ℝ) (νH : Measure ℝ) (κ : ℝ → ℝ) (U : Measure ℝ),
      0 < a0 ∧ 0 ≤ d0 ∧ νH (Set.Iic 0) = 0 ∧
      IntegrableOn (fun x : ℝ => min x 1) (Set.Ioi (0 : ℝ)) νH ∧
      (∀ θ : ℝ, 0 ≤ θ → κ θ = a0 + d0 * θ +
        ∫ x in Set.Ioi (0 : ℝ), (1 - Real.exp (-θ * x)) ∂νH) ∧
      (∀ θ : ℝ, 0 ≤ θ → (∫ pair, Real.exp (-θ * B1.expMaximum X e pair) ∂(P.prod ν)) = a0 / κ θ) ∧
      U (Set.Iio 0) = 0 ∧
      (∀ θ : ℝ, 0 < θ →
        (∫ t in Set.Ici (0 : ℝ), Real.exp (-θ * t) ∂U) = 1 / κ θ)),
    ∀ t : ℝ, 0 ≤ t → 0 < (Q n).eval t →
      0 < (Q (n - 1)).eval t := by
  sorry

end Kyprianou.Ch09
