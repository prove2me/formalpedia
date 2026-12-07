-- Prove2me | Theorems.hex_72.hex_a9.Thm_Kyprianou_Ch10_Draft_exercise_10_2_ii_repaired_potential_identity_v2
-- name    : Kyprianou.Ch10.Draft.exercise_10_2_ii_repaired_potential_identity_v2
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-07T08:54:15.089489+00:00
-- url     : https://prove2.me/theorems/72a9f67e-04e0-5884-af0d-2cab35de7689
-- title:
--   Potential identity for the conditioned process under non-degeneracy and a genuine scale function
-- statement:
--   Kyprianou (2006), Chapter 10, Exercise 10.2(ii); second repair of the potential-identity leaf. The first repair (Kyprianou.Ch10.Draft.exercise_10_2_ii_repaired_potential_identity, 013e6219) added the pointwise non-degeneracy hypothesis but not the two hypotheses the published Proved content requires: the scale function must be continuous and strictly positive on the positive halfline. IsZeroScaleFunction is an almost-everywhere condition (Exercise102Repair.zero_scale_single_point_change proves a single-point change preserves it), so continuity is strictly stronger than the zero-scale hypothesis and is not derivable from it; this card carries it explicitly. Original PDF SHA-256 3696f4b3373cabcd968e300994fdd70a04df97b57a16837ad672bac5a1c269bf.
-- source:
--   Kyprianou (2006), Chapter 10, Exercise 10.2; round eighteen second repair of the Exercise 10.2 leaves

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
open Kyprianou.Ch10.StageDExercises (IsLevyConditioning IsZeroScaleFunction)

theorem Kyprianou.Ch10.Draft.exercise_10_2_ii_repaired_potential_identity_v2 :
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
              (volume : Measure ℝ))):= by
  sorry
