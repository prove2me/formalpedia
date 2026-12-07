-- Prove2me | Theorems.hex_5c.hex_23.Thm_Kyprianou_Ch10_Lamperti_reverse_cadlag_modification
-- name    : Kyprianou.Ch10.Lamperti.reverse_cadlag_modification
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-06T21:06:19.571797+00:00
-- url     : https://prove2.me/theorems/5c238f2e-e13a-55b6-a1c4-8849e0fc4e20
-- title:
--   Reverse Lamperti: every a.s.-cadlag CSBP has an everywhere-right-continuous modification with the same laws
-- statement:
--   Cadlag modification (obstruction O1 repair) for the reverse Lamperti direction. Every continuous-state branching process Y with branching property, path Markov property, almost surely cadlag paths and identified branching mechanism T has a modification Y' with the same laws whose paths are right-continuous at every time for every sample point, which keeps the branching, path-Markov and identified-mechanism packages, and whose reverse-Lamperti values agree with Y's almost surely under each law.
-- source:
--   Kyprianou (2006), Chapter 10, Theorem 10.2 (Lamperti transformation); reverse-direction decomposition (stage S3) of Kyprianou.Ch10.Draft.result_10_2_reverse (card #2 of mission 18389c6b). R1 is the O1 cadlag-modification repair; R2 is the Lamperti inverse construction on the coupled extension.

import Definitions.hex_e2.hex_ed.Def_Kyprianou_Ch10_DraftSourceBundle
set_option autoImplicit false
open Filter Set ProbabilityTheory MeasureTheory
open scoped NNReal ENNReal

theorem Kyprianou.Ch10.Lamperti.reverse_cadlag_modification :
    ∀ (Ω : Type) (m : MeasurableSpace Ω),
      letI : MeasurableSpace Ω := m
      ∀ (Y : Kyprianou.Ch10.CSBPRaw Ω) (T : Kyprianou.Ch10.Mechanism.Parameters),
        Kyprianou.Ch10.HasBranching Y →
        Kyprianou.Ch10.HasPathMarkov Y →
        Kyprianou.Ch10.StageDPathwise.HasAlmostSureCadlag Y →
        Kyprianou.Ch10.HasIdentifiedMechanism Y T →
        ∃ Y' : Kyprianou.Ch10.CSBPRaw Ω,
          (∀ x : Kyprianou.Ch10.Time, Y'.law x = Y.law x) ∧
          (∀ (ω : Ω) (t : Kyprianou.Ch10.Time),
            Tendsto (fun s : Kyprianou.Ch10.Time => Y'.process s ω)
              (nhdsWithin t (Set.Ici t)) (nhds (Y'.process t ω))) ∧
          Kyprianou.Ch10.HasBranching Y' ∧
          Kyprianou.Ch10.HasPathMarkov Y' ∧
          Kyprianou.Ch10.HasIdentifiedMechanism Y' T ∧
          (∀ x : Kyprianou.Ch10.Time, ∀ᵐ ω ∂ Y.law x, ∀ t : Kyprianou.Ch10.Time,
            Kyprianou.Ch10.lampertiReverse Y' ω t =
              Kyprianou.Ch10.lampertiReverse Y ω t) := by
  sorry
