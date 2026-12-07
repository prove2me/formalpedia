-- Prove2me | Theorems.hex_c7.hex_2b.Thm_Kyprianou_Ch10_Draft_exercise_10_2_iii_repaired
-- name    : Kyprianou.Ch10.Draft.exercise_10_2_iii_repaired
-- status  : Open
-- author  : @pageman
-- created : 2026-12-06T20:45:18.633299+00:00
-- url     : https://prove2.me/theorems/c72b53e0-aa06-50a7-87d5-d4b0e188df02
-- title:
--   Exercise 10.2(iii) REPAIRED twin: non-degeneracy hypothesis, corrected two-point formula, continuous scale function
-- statement:
--   Repaired twin of Exercise 10.2(iii) (Kyprianou 2006, Ch.10). Identical to Kyprianou.Ch10.Draft.exercise_10_2_iii except for three changes, all from the repair design of 2026-12-07. (1) A non-degeneracy hypothesis is inserted after the slope hypothesis: there exists theta > 0 with 0 < psi(theta). This kills the refutation models (the zero mechanism psi == 0 admits no such theta), and in context it delivers psi(theta) > 0 for every theta > 0 and a finite right-inverse. (2) The two-point clause is corrected: the card's 1 - (y/x)*(W(x-y)/W(z-y)) is false even for genuine critical Feller (it gives 5/6 where the true Bessel(3) scale value is 2/3 exactly); the repaired clause is 1 - (y/x)*(W(z-x)/W(z-y)), the dual two-sided exit formula with downward creeping. (3) Continuous W is required after IsZeroScaleFunction, since the Laplace identity pins W only almost everywhere while the two-point clause evaluates W at points. The tendsto clause (conditioned process drifts to infinity almost surely) is unchanged. The published iii and the parent exercise_10_2 are untouched; this is a preparatory, ruling-preserving twin.
-- source:
--   Kyprianou (2006), Chapter 10, Exercise 10.2(iii); repaired twin prepared 2026-12-07 (non-degeneracy hypothesis + corrected two-point formula W(z-x) + Continuous W). Original PDF SHA-256 3696f4b3373cabcd968e300994fdd70a04df97b57a16837ad672bac5a1c269bf.

import Definitions.hex_e2.hex_ed.Def_Kyprianou_Ch10_DraftSourceBundle
set_option autoImplicit false
open Filter Set ProbabilityTheory MeasureTheory
open scoped NNReal ENNReal
open Kyprianou.Ch10

theorem Kyprianou.Ch10.Draft.exercise_10_2_iii_repaired :
    ∀ (Ω : Type) (m : MeasurableSpace Ω),
      letI : MeasurableSpace Ω := m
      ∀ (X : Levy.PositiveJumpPaths Ω) (T : Mechanism.Parameters),
        Levy.HasLevyLaw X →
        HasKilledLaplaceExponent X (fun _ : Ω => (⊤ : Mass)) T →
        T.killing = 0 →
        (∃ slope : EReal,
          HasRightSlope (Mechanism.psi T) slope ∧ 0 ≤ slope) →
        (∃ θ : Time, 0 < θ ∧ 0 < Mechanism.psi T θ) →
        (CriticalMechanism (Mechanism.psi T) →
        ∀ (x : Time), 0 < x →
          ∀ (C : Conditioning.CandidateLaw Ω) (W : Time → ℝ),
            Kyprianou.Ch10.StageDExercises.IsLevyConditioning X x C →
            Kyprianou.Ch10.StageDExercises.IsZeroScaleFunction T W →
            Continuous W →
            (∀ (y z : ℝ), 0 ≤ y → y < (x : ℝ) → (x : ℝ) < z →
              C.tilted {ω | Kyprianou.Ch10.StageDExercises.firstAbove X z ω <
                Kyprianou.Ch10.StageDExercises.firstBelow X y ω} =
                ENNReal.ofReal (1 -
                  (y / (x : ℝ)) *
                    (W (Real.toNNReal ((z : ℝ) - (x : ℝ))) /
                      W (Real.toNNReal (z - y))))) ∧
            C.tilted {ω | Tendsto (fun t : Time => X.path t ω) atTop atTop} = 1)
  := by
  sorry
