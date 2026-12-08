-- Prove2me | Theorems.hex_6b.hex_d3.Thm_Kyprianou_Ch10_Draft_exercise_10_3_ii_tilted_supermartingale
-- name    : Kyprianou.Ch10.Draft.exercise_10_3_ii_tilted_supermartingale
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-07T10:33:53.890761+00:00
-- url     : https://prove2.me/theorems/6bd3210b-d71a-5906-84bb-6718c389bb6c
-- title:
--   Tilted supermartingale one-step inequality for Exercise 10.3 part (ii) (Missing Lemma 3)
-- statement:
--   The escape test function f(m) = 1/(1+m) is a supermartingale under the tilted (size-biased, survival-conditioned) law of a critical continuous-state branching process, in set-integral form: for every pair of times s and t and every event A in the natural history up to s, the tilted expectation of f(Y_{s+t}) over A is at most the tilted expectation of f(Y_s) over A. The pointwise inequality QT_t f <= f is Jensen for the concave function g(z) = z/(1+z) together with the critical first moment E_y[Y_t] = y (rho = 0); the set form follows from the tilted path Markov property (L1) by monotone class. Together with marginal escape of the tilted law (M0, from L1 + L2), this closes Exercise 10.3(ii): f(Y_t) converges a.s. to a limit of mean zero, hence f(Y_t) -> 0 a.s., hence Y_t -> infinity a.s. under the tilted law.
-- source:
--   Kyprianou (2006), Chapter 10, Exercise 10.3, part ii; Missing Lemma 3 of the part-(ii) assembly (closers leaf 4, 2026-12-07). The VERDICT.md geometric-skeleton argument does not close from L1+L2 alone (returns inside a mesh interval are invisible to a deterministic skeleton); the supermartingale route is the closer that needs no strong Markov. Second attempt: first attempt failed on an unclosed parenthesis in the statement (missing close for the (rho = 0 -> ... ) group); fixed.

import Definitions.hex_e2.hex_ed.Def_Kyprianou_Ch10_DraftSourceBundle
set_option autoImplicit false
open Filter Set ProbabilityTheory MeasureTheory
open scoped NNReal ENNReal
open Kyprianou.Ch10

theorem Kyprianou.Ch10.Draft.exercise_10_3_ii_tilted_supermartingale :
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
        ∀ (s t : Time) (A : Set Ω), MeasurableSet[naturalPast Y s] A →
          (∫⁻ ω in A, ENNReal.ofReal (1 / (1 + (Y.process (s + t) ω).toReal)) ∂ C.tilted) ≤
          (∫⁻ ω in A, ENNReal.ofReal (1 / (1 + (Y.process s ω).toReal)) ∂ C.tilted)) := by
  sorry
