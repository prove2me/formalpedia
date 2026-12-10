-- Prove2me | Theorems.hex_b1.hex_52.Thm_Kyprianou_Ch10_Draft_exercise_10_3_ii_tilted_right_continuous
-- name    : Kyprianou.Ch10.Draft.exercise_10_3_ii_tilted_right_continuous
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-09T06:07:10.811241+00:00
-- url     : https://prove2.me/theorems/b1529310-a8dc-593f-81a2-03ec8aabe470
-- title:
--   Exercise 10.3 part (ii) repaired: tilted escape under tilted right-continuity
-- statement:
--   The repaired part (ii) of Exercise 10.3 in Kyprianou (2006), Chapter 10: under all the hypotheses of part (ii) with rho = 0, plus the hypothesis that the paths of Y are right-continuous almost surely under the tilted (size-biased, survival-conditioned) law C.tilted, the tilted population escapes to infinity almost surely under C.tilted, i.e. C.tilted {Y_t -> infinity} = 1. The unrepaired statement (536ac9fe) is FALSE as formalized: IsPopulationConditioning pins C.tilted only on the path sigma-algebra, while escape is a tail event, so no proof exists without a tilted path-regularity hypothesis (F20). The repair adds exactly that hypothesis, in Tendsto (nhdsWithin) form, and nothing else.
-- source:
--   Kyprianou (2006), Chapter 10, Exercise 10.3, part ii, repaired with a tilted right-continuity hypothesis (F20 repair, 2026-12-08/09). The unrepaired statement is 536ac9fe (Open, false as formalized).

import Definitions.hex_e2.hex_ed.Def_Kyprianou_Ch10_DraftSourceBundle
set_option autoImplicit false
open Filter Set ProbabilityTheory MeasureTheory
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10

theorem Kyprianou.Ch10.Draft.exercise_10_3_ii_tilted_right_continuous :
    ∀ (Ω : Type) (m : MeasurableSpace Ω),
      letI : MeasurableSpace Ω := m
      ∀ (Y : CSBPRaw Ω) (T : Mechanism.Parameters) (rho : ℝ),
  HasBranching Y → HasPathMarkov Y → HasCadlagPaths Y →
  ConservativePopulation Y → HasIdentifiedMechanism Y T →
  HasRightSlope (Mechanism.psi T) (rho : EReal) →
  0 ≤ rho → T.killing = 0 →
  Tendsto
    (fun θ : Time =>
      deriv (fun r : ℝ => Mechanism.psi T (Real.toNNReal r)) (θ : ℝ))
    atTop atTop →
  (∃ a : Time, 0 < a ∧
    (∫⁻ s in Set.Ici (a : ℝ),
      (if 0 < Mechanism.psi T (Real.toNNReal s) then
        ENNReal.ofReal (1 / Mechanism.psi T (Real.toNNReal s))
       else (⊤ : Mass)) ∂ (volume : Measure ℝ)) < ⊤) →
    (rho = 0 →
    ∀ x : Time, 0 < x →
      ∀ C : Conditioning.CandidateLaw Ω,
        Kyprianou.Ch10.StageDConditioning.IsPopulationConditioning Y rho x C →
        (∀ᵐ ω ∂ C.tilted, ∀ t : Time,
          Tendsto (Y.process · ω) (𝓝[Ici t] t) (𝓝 (Y.process t ω))) →
          C.tilted {ω | Tendsto (fun t : Time => Y.process t ω) atTop (nhds ⊤)} = 1) := by
  sorry
