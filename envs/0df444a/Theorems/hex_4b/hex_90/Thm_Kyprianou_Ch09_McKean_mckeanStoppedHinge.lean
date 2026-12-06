-- Prove2me | Theorems.hex_4b.hex_90.Thm_Kyprianou_Ch09_McKean_mckeanStoppedHinge
-- name    : Kyprianou.Ch09.McKean.mckeanStoppedHinge
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T19:19:03.745511+00:00
-- url     : https://prove2.me/theorems/4b9043e7-195e-5968-8be9-798515e856b6
-- title:
--   Actual stopped excessiveness of the McKean killed-infimum candidate
-- statement:
--   The normalized expected put based on the killed infimum has discounted expectation at any admissible stopping time no greater than its initial value. Equality holds at any admissible time no later than the first strict lower passage at the proposed barrier, including the barrier time itself and zero terminal payoff at an infinite stop.
-- source:
--   Kyprianou (2006), Theorem 9.2 proof, pp. 243–244.

import Definitions.hex_c9.hex_41.Def_Kyprianou_Ch09_SourceMcKean
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Kyprianou.Ch09.B1
open scoped NNReal

theorem Kyprianou.Ch09.McKean.mckeanStoppedHinge
    {Ω E : Type} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (ν : Measure E) [IsProbabilityMeasure ν]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (X : ℝ≥0 → Ω → ℝ) (e : E → WithTop ℝ≥0) (q K : ℝ)
    (hX : SourceModel P X F) (hClock : AEMeasurable e ν)
    (hK : 0 < K) (hDomain : McKeanDomain P ν X q e) :
    ∀ x : ℝ,
      let m := killedInfimumMoment P ν X e
      let z := Real.log (K*m)
      let τ := firstStrictBelow (fun t ω => x + X t ω) z
      let V := mckeanPutFormula P ν X e K
      (∀ σ, AdmissibleStop F σ →
        (∫ ω, stoppedGain X V q x (fun _ => 0) σ ω ∂P) ≤ V x) ∧
      (∀ σ, AdmissibleStop F σ → (∀ᵐ ω ∂P, σ ω ≤ τ ω) →
        (∫ ω, stoppedGain X V q x (fun _ => 0) σ ω ∂P) = V x) := by
  sorry
