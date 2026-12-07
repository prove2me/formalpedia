-- Prove2me | Theorems.hex_7d.hex_be.Thm_Kyprianou_Ch10_Lamperti_reverse_coupled_construction
-- name    : Kyprianou.Ch10.Lamperti.reverse_coupled_construction
-- status  : Open
-- author  : @pageman
-- created : 2026-12-06T21:06:28.527823+00:00
-- url     : https://prove2.me/theorems/7dbe3cf4-e8f3-580b-b6e8-1f8e7cd95401
-- title:
--   Reverse Lamperti: an everywhere-right-continuous CSBP is a time-changed killed Levy process on a coupled extension
-- statement:
--   Lamperti inverse construction (the heart of the reverse direction of Kyprianou Theorem 10.2). Given a CSBP Y' with branching property, path Markov property and identified mechanism T, everywhere right-continuous paths, the same laws as Y, and reverse-Lamperti values agreeing with Y's almost surely, there is an enlarged space with a measurable lift, a spectrally positive Levy process with independent killing of killed Laplace exponent T and exponential killing at rate T.killing, whose laws push forward to Y's laws and whose killed paths equal lampertiReverse Y along the lift almost surely, for every positive initial mass.
-- source:
--   Kyprianou (2006), Chapter 10, Theorem 10.2 (Lamperti transformation); reverse-direction decomposition (stage S3) of Kyprianou.Ch10.Draft.result_10_2_reverse (card #2 of mission 18389c6b). R1 is the O1 cadlag-modification repair; R2 is the Lamperti inverse construction on the coupled extension.

import Definitions.hex_e2.hex_ed.Def_Kyprianou_Ch10_DraftSourceBundle
set_option autoImplicit false
open Filter Set ProbabilityTheory MeasureTheory
open scoped NNReal ENNReal

theorem Kyprianou.Ch10.Lamperti.reverse_coupled_construction :
    ∀ (Ω : Type) (m : MeasurableSpace Ω),
      letI : MeasurableSpace Ω := m
      ∀ (Y Y' : Kyprianou.Ch10.CSBPRaw Ω) (T : Kyprianou.Ch10.Mechanism.Parameters),
        Kyprianou.Ch10.HasBranching Y' →
        Kyprianou.Ch10.HasPathMarkov Y' →
        Kyprianou.Ch10.HasIdentifiedMechanism Y' T →
        (∀ (ω : Ω) (t : Kyprianou.Ch10.Time),
          Tendsto (fun s : Kyprianou.Ch10.Time => Y'.process s ω)
            (nhdsWithin t (Set.Ici t)) (nhds (Y'.process t ω))) →
        (∀ x : Kyprianou.Ch10.Time, Y'.law x = Y.law x) →
        (∀ x : Kyprianou.Ch10.Time, ∀ᵐ ω ∂ Y.law x, ∀ t : Kyprianou.Ch10.Time,
          Kyprianou.Ch10.lampertiReverse Y' ω t =
            Kyprianou.Ch10.lampertiReverse Y ω t) →
        ∃ (Ω' : Type) (m' : MeasurableSpace Ω'),
          letI : MeasurableSpace Ω' := m'
          ∃ (lift : Ω' → Ω) (X : Kyprianou.Ch10.Levy.PositiveJumpPaths Ω')
            (kill : Ω' → Kyprianou.Ch10.Mass),
            Measurable lift ∧
            Kyprianou.Ch10.Levy.HasLevyLaw X ∧
            Kyprianou.Ch10.IndependentKilling X kill ∧
            Kyprianou.Ch10.HasKilledLaplaceExponent X kill T ∧
            (∀ x : Kyprianou.Ch10.Time, 0 < x →
              Kyprianou.Ch10.Killing.HasExponentialKilling
                (X.law (x : ℝ)) kill T.killing) ∧
            (∀ x : Kyprianou.Ch10.Time, 0 < x →
              (X.law (x : ℝ)).map lift = Y.law x) ∧
            (∀ x : Kyprianou.Ch10.Time, 0 < x →
              (∀ᵐ ω ∂ X.law (x : ℝ), ∀ t : Kyprianou.Ch10.Time,
                Kyprianou.Ch10.Killing.atLifetime X.path
                  (Kyprianou.Ch10.Killing.firstLifetime
                    (Kyprianou.Ch10.Levy.firstStrictNegative X.path) kill) t ω =
                  Kyprianou.Ch10.lampertiReverse Y (lift ω) t)) := by
  sorry
