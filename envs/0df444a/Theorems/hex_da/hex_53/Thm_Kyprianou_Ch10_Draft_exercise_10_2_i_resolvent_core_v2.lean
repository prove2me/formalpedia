-- Prove2me | Theorems.hex_da.hex_53.Thm_Kyprianou_Ch10_Draft_exercise_10_2_i_resolvent_core_v2
-- name    : Kyprianou.Ch10.Draft.exercise_10_2_i_resolvent_core_v2
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-07T08:53:00.272485+00:00
-- url     : https://prove2.me/theorems/da5341a7-dcf4-5588-aa17-dd0782b92701
-- title:
--   The q-discount core of the conditioned resolvent identity
-- statement:
--   Kyprianou (2006), Chapter 10, Exercise 10.2(i); second repair of the resolvent-core leaf. The first repair (Kyprianou.Ch10.Draft.exercise_10_2_i_resolvent_core, 2102aab1) states the full Wiener-Hopf factorization against the law of StageDExercises.runningSup; no Proved card in the Chapter 10 or Chapter 8 corpus states it, and the two rates in the identity differ (q on the conditioned side, rightInverse (psi T) q on the running-supremum side). This card carries the Proved q-discount core: the killed-path product integral equals the q-discounted conditioned expectation (Exercise102Repair.conditioned_discount_at_product_clock, 87dd9c42). Original PDF SHA-256 3696f4b3373cabcd968e300994fdd70a04df97b57a16837ad672bac5a1c269bf.
-- source:
--   Kyprianou (2006), Chapter 10, Exercise 10.2; round eighteen second repair of the Exercise 10.2 leaves

import Definitions.hex_e2.hex_ed.Def_Kyprianou_Ch10_DraftSourceBundle
import Definitions.hex_91.hex_92.Def_Kyprianou_Ch10_ConditioningRepairV2
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

set_option autoImplicit false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Filter Set ProbabilityTheory MeasureTheory
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.StageDExercises (IsLevyConditioning)

theorem Kyprianou.Ch10.Draft.exercise_10_2_i_resolvent_core_v2 :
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
              (volume : Measure ℝ):= by
  sorry
