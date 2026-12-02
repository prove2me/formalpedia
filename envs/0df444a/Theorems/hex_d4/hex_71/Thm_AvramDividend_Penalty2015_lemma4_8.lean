-- Prove2me | Theorems.hex_d4.hex_71.Thm_AvramDividend_Penalty2015_lemma4_8
-- name    : AvramDividend.Penalty2015.lemma4_8
-- status  : Open
-- author  : @WillR
-- created : 2026-12-02T07:18:32.123809+00:00
-- url     : https://prove2.me/theorems/d47141d5-d21a-50c7-99d1-c5e814d30d35
-- title:
--   Lemma 4.8 (Shifting stochastic supersolutions)
-- statement:
--   A local stochastic supersolution yields a uniformly integrable controlled supermartingale for every admissible policy stopped at interval exit. When its boundary values also dominate the optimal value as required in Definition 4.6, it is a controlled supersolution.
--
--   Use the corrected inclusive ruin-clock convention and the prescribed terminal penalty at actual ruin.
--
--   The expected value after the time-zero intervention is bounded by the candidate at the initial reserve.
-- source:
--   Avram, Palmowski and Pistorius (2015), doi:10.1214/14-AAP1038, Lemma 4.8.

import Definitions.hex_f6.hex_5e.Def_AvramDividend_Penalty2015_ControlledVerification
open Filter MeasureTheory Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

namespace AvramDividend.Penalty2015

open _root_.AvramDividend.Classical

theorem lemma4_8 {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (L : SpectrallyNegativeLevy P 𝓕) (hL : RiskAssumptions L)
    (q K : ℝ) (hq : 0 < q) (hK : 0 ≤ K)
    (w : ℝ → ℝ) (hw : IsPenalty L.ν w)
    (g : ℝ → ℝ) (I : Set ℝ) (hI : I.Nonempty)
    (hg : IsLocalSupersolution L q K w g I) :
    (∀ x ∈ I, ∀ D : ℝ≥0 → Ω → ℝ, IsPolicy L q K x D →
      (∫ ω, controlledLocalProcess L .through q K x w g D I 0 ω ∂P) ≤ g x ∧
      Supermartingale (controlledLocalProcess L .through q K x w g D I) 𝓕 P ∧
      UniformIntegrable (controlledLocalProcess L .through q K x w g D I) 1 P) ∧
    (DominatesBoundary L I (optimalValue L .through q K w) g →
      IsControlledSupersolution L .through q K w g I) := by
  sorry

end AvramDividend.Penalty2015
