-- Prove2me | Theorems.hex_6b.hex_44.Thm_Kyprianou_Ch09_AppellLane_appellStoppedUpperBound
-- name    : Kyprianou.Ch09.AppellLane.appellStoppedUpperBound
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T04:55:56.670633+00:00
-- url     : https://prove2.me/theorems/6b444ed2-2058-5d2e-a130-5f798df5bdc7
-- title:
--   Appell candidate bounds every admissible stopped reward
-- statement:
--   Use the monotone future maximum kernel and the Appell mean-value identity to compare each stopped payoff with the threshold candidate.
-- source:
--   Kyprianou (2006), Chapter 9.

import Definitions.hex_b8.hex_ca.Def_Kyprianou_Ch09_SourceAppell
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Definitions.hex_7a.hex_3f.Def_Kyprianou_Ch09_SourceCore

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Set Kyprianou.Ch09.B1
open scoped NNReal ENNReal

/-- Truncating at the largest nonnegative root produces a nonnegative,
nondecreasing reward whose expectation dominates the positive-part power. -/

theorem Kyprianou.Ch09.AppellLane.appellStoppedUpperBound {Ω E : Type} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P] (ν : Measure E) [IsProbabilityMeasure ν]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (X : ℝ≥0 → Ω → ℝ) (e : E → WithTop ℝ≥0) (q : ℝ)
    (hX : SourceModel P X F) (hq : 0 < q) (hExp : ExponentialHorizon ν q e)
    (hY : AEMeasurable (expMaximum X e) (P.prod ν))
    (hY0 : ∀ᵐ p ∂(P.prod ν), 0 ≤ expMaximum X e p)
    (Q : Polynomial ℝ) (n : ℕ) (hn : 1 ≤ n) (z x : ℝ)
    (hbelow : ∀ u, 0 ≤ u → u < z → Q.eval u ≤ 0)
    (habove : ∀ u, z ≤ u → 0 ≤ Q.eval u)
    (hinc : MonotoneOn Q.eval (Ici z))
    (hmean : ∀ s : ℝ, Integrable (fun p => Q.eval (s + expMaximum X e p)) (P.prod ν) ∧
      (∫ p, Q.eval (s + expMaximum X e p) ∂(P.prod ν)) = s ^ n)
    (τ : Ω → WithTop ℝ≥0) (hτ : AdmissibleStop F τ) :
    Integrable (stoppedGain X (powerGain n) q x (fun _ => 0) τ) P ∧
    (∫ w, stoppedGain X (powerGain n) q x (fun _ => 0) τ w ∂P) ≤
      appellCandidateValue P ν X e Q z x := by sorry
