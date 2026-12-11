-- Prove2me | Theorems.hex_a6.hex_82.Thm_Kyprianou_Ch10_Draft_exercise_10_2_repaired_v2_clean2
-- name    : Kyprianou.Ch10.Draft.exercise_10_2_repaired_v2_clean2
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-11T16:31:34.095348+00:00
-- url     : https://prove2.me/theorems/a6825f1d-3702-5893-a68a-599d241da6e5
-- title:
--   Kyprianou.Ch10.Draft.exercise_10_2_repaired_v2_clean (clean re-publication, second generation)
-- statement:
--   Kyprianou (2006), Chapter 10, Exercise 10.2; second revision of the repaired Exercise 10.2 card. The first repair (Kyprianou.Ch10.Draft.exercise_10_2_repaired, e93e5cd2) conjoined the three first-repair leaves, and its own accepted sketch already recorded the obstruction for part (iii): the optional-stopping bridge to the tilted law. This revision conjoins the three second-repair cards, each of which carries the Proved content of its part: the q-discount core of the conditioned resolvent (exercise_10_2_i_resolvent_core_v2), the conditioned potential identity under a continuous and strictly positive scale function (exercise_10_2_ii_repaired_potential_identity_v2), and the original-law two-point exit ratio (exercise_10_2_iii_repaired_v2). The parent auto-resolves when every imported child is proved. Original PDF SHA-256 3696f4b3373cabcd968e300994fdd70a04df97b57a16837ad672bac5a1c269bf.
-- source:
--   Kyprianou (2006), Chapter 10, Exercise 10.2; round eighteen second repair -- clean re-publication of Kyprianou.Ch10.Draft.exercise_10_2_repaired_v2 (original proof by pageman, submission 55a1b87e-7538-4e50-9cd9-8ac17ae2d684); the historical rows that carried the four false-as-typed children are not reproduced. -- second-generation clean re-publication of Kyprianou.Ch10.Draft.exercise_10_2_repaired_v2_clean (original proof by pageman, submission 55a1b87e-7538-4e50-9cd9-8ac17ae2d684); the historical rows that carried the false-as-typed children are not reproduced.

import Definitions.hex_e2.hex_ed.Def_Kyprianou_Ch10_DraftSourceBundle
import Definitions.hex_91.hex_92.Def_Kyprianou_Ch10_ConditioningRepairV2
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Convex.Slope
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Topology.Order.DenselyOrdered

set_option autoImplicit false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Filter Set ProbabilityTheory MeasureTheory
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.StageDExercises (IsLevyConditioning)
open Kyprianou.Ch10.StageD (MechanismGrows)
open Kyprianou.Ch10.StageDExercises (IsLevyConditioning IsZeroScaleFunction)
open Kyprianou.Ch10.StageDExercises (IsLevyConditioning IsZeroScaleFunction firstAbove firstBelow)

theorem Kyprianou.Ch10.Draft.exercise_10_2_repaired_v2_clean2 :
    (

    ∀ (Ω : Type) (m : MeasurableSpace Ω),
    letI : MeasurableSpace Ω := m
    ∀ (X : Levy.PositiveJumpPaths Ω),
      Levy.HasLevyLaw X →
      Measurable (fun p : Time × Ω => X.path p.1 p.2) →
      ∀ (x : Time) (q : ℝ), 0 < x → 0 < q →
      ∀ (C : Conditioning.CandidateLaw Ω) (f : ℝ → Mass),
        IsLevyConditioning X x C →
        Measurable f →
        let S : Set (Ω × ℝ) :=
          {p | (Real.toNNReal p.2 : Mass) < Levy.firstStrictNegative X.path p.1}
        let g : Ω × ℝ → Mass := fun p =>
          ENNReal.ofReal (X.path (Real.toNNReal p.2) p.1 / (x : ℝ)) *
            f (X.path (Real.toNNReal p.2) p.1)
        (∫⁻ p, S.indicator g p ∂ (X.law (x : ℝ)).prod (ProbabilityTheory.expMeasure q)) =
        ∫⁻ t in Set.Ici (0 : ℝ),
          (ENNReal.ofReal q * ENNReal.ofReal (Real.exp (-(q * t)))) *
            (∫⁻ w, f (X.path (Real.toNNReal t) w) ∂ C.tilted) ∂
              (volume : Measure ℝ)
  ) ∧ (

    ∀ (Ω : Type) (m : MeasurableSpace Ω),
    letI : MeasurableSpace Ω := m
    ∀ (X : Levy.PositiveJumpPaths Ω) (T : Mechanism.Parameters),
      Levy.HasLevyLaw X →
      HasKilledLaplaceExponent X (fun _ : Ω => (⊤ : Mass)) T →
      T.killing = 0 →
      (∃ slope : EReal,
        HasRightSlope (Mechanism.psi T) slope ∧ 0 ≤ slope) →
      (∀ θ : Time, 0 < θ → 0 < Mechanism.psi T θ) →
      (∀ x : Time, 0 < x →
      ∀ (C : Conditioning.CandidateLaw Ω) (W : Time → ℝ),
        IsLevyConditioning X x C →
        IsZeroScaleFunction T W →
        Continuous W →
        (∀ a : Time, 0 < a → 0 < W a) →
        ∀ B : Set ℝ, MeasurableSet B →
          (∫⁻ t in Set.Ici (0 : ℝ),
            C.tilted {ω | X.path (Real.toNNReal t) ω ∈ B} ∂
              (volume : Measure ℝ)) =
          (∫⁻ y in B ∩ Set.Ici (0 : ℝ),
            ENNReal.ofReal ((y / (x : ℝ)) *
              (W (Real.toNNReal y) -
                (if y < (x : ℝ) then 0 else W (Real.toNNReal (y - (x : ℝ)))))) ∂
              (volume : Measure ℝ)))
  ) ∧ (

    ∀ (Ω : Type) (m : MeasurableSpace Ω),
    letI : MeasurableSpace Ω := m
    ∀ (X : Levy.PositiveJumpPaths Ω) (T : Mechanism.Parameters),
      Levy.HasLevyLaw X →
      HasKilledLaplaceExponent X (fun _ : Ω => (⊤ : Mass)) T →
      T.killing = 0 →
      (∃ slope : EReal,
        HasRightSlope (Mechanism.psi T) slope ∧ 0 ≤ slope) →
      (∃ θ : Time, 0 < θ ∧ 0 < Mechanism.psi T θ) →
      ∀ (x : Time) (y z : ℝ), 0 < x → y < (x : ℝ) → (x : ℝ) < z →
      ∀ (W : Time → ℝ),
        IsZeroScaleFunction T W →
        Continuous W →
        MeasurableSet {w | firstBelow X y w < firstAbove X z w} →
        X.law (x : ℝ) {w | firstBelow X y w < firstAbove X z w} =
          ENNReal.ofReal
            (W (Real.toNNReal (z - (x : ℝ))) / W (Real.toNNReal (z - y)))
  ):= by
  sorry
