-- Prove2me | Theorems.hex_93.hex_45.Thm_Kyprianou_Ch10_Draft_exercise_10_2_iii_repaired_v2_clean2
-- name    : Kyprianou.Ch10.Draft.exercise_10_2_iii_repaired_v2_clean2
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-11T16:32:15.728967+00:00
-- url     : https://prove2.me/theorems/93459f8b-e776-5df0-8fa1-18c41341cf7b
-- title:
--   Kyprianou.Ch10.Draft.exercise_10_2_iii_repaired_v2_clean (clean re-publication, second generation)
-- statement:
--   Kyprianou (2006), Chapter 10, Exercise 10.2(iii); second repair of the two-point exit leaf. The first repair (Kyprianou.Ch10.Draft.exercise_10_2_iii_repaired, c72b53e0) asks for the tilted-law two-point formula together with escape of the conditioned process to plus infinity; the published Proved content is the original-law two-point exit ratio (Exercise102Repair.original_lower_exit_scale_ratio, 04e43fd4), and the optional-stopping bridge to the tilted law and the escape statement have no Proved content in the corpus. This card carries the Proved form. Original PDF SHA-256 3696f4b3373cabcd968e300994fdd70a04df97b57a16837ad672bac5a1c269bf.
-- source:
--   Kyprianou (2006), Chapter 10, Exercise 10.2; round eighteen second repair of the Exercise 10.2 leaves -- clean re-publication of Kyprianou.Ch10.Draft.exercise_10_2_iii_repaired_v2 (original proof by pageman, submission d1c0eeaf-6deb-4efc-b65a-a3a55fdd9903); the historical rows that carried the four false-as-typed children are not reproduced. -- second-generation clean re-publication of Kyprianou.Ch10.Draft.exercise_10_2_iii_repaired_v2_clean (original proof by pageman, submission d1c0eeaf-6deb-4efc-b65a-a3a55fdd9903); the historical rows that carried the false-as-typed children are not reproduced.

import Definitions.hex_e2.hex_ed.Def_Kyprianou_Ch10_DraftSourceBundle
import Mathlib.Analysis.Convex.Slope
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Topology.Order.DenselyOrdered

set_option autoImplicit false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Filter Set ProbabilityTheory MeasureTheory
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.StageD (MechanismGrows)
open Kyprianou.Ch10.StageDExercises (IsLevyConditioning IsZeroScaleFunction firstAbove firstBelow)

theorem Kyprianou.Ch10.Draft.exercise_10_2_iii_repaired_v2_clean2 :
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
            (W (Real.toNNReal (z - (x : ℝ))) / W (Real.toNNReal (z - y))):= by
  sorry
