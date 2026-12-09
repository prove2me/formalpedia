-- Prove2me | Theorems.hex_95.hex_ac.Thm_Kyprianou_Ch10_Draft_reverse_coupled_construction_from_y
-- name    : Kyprianou.Ch10.Draft.reverse_coupled_construction_from_y
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-09T03:54:01.451495+00:00
-- url     : https://prove2.me/theorems/95acc1e3-9935-56ca-a3b9-980e883171bb
-- title:
--   Route 1 assembly: reverse coupled construction from Y's hypotheses (R2 conclusion without R2 v1)
-- statement:
--   Let Y be a continuous-state branching process with branching property, path-Markov property, almost surely cadlag paths, and identified mechanism T. Then there is a coupled extension: a measurable space with a lift map, a spectrally positive Levy process X on it, and an independent killing time, such that X has the killed Laplace exponent of T, the killing is exponential with rate T.killing under each law X.law(x) for x > 0, the pushed-forward law (X.law(x)).map lift equals Y.law(x), and almost surely under X.law(x) the killed Levy path, stopped at the first lifetime, equals the reverse Lamperti transform of Y along the lift, for all times t. This is the Route 1 assembly for the R2 glue: it proves the conclusion of R2 from Y's own hypotheses, with the cadlag modification built explicitly, instead of proving R2 v1 as stated. Formalization Note: the statement is R2 v1's conclusion verbatim, with Y's four hypotheses as inputs in place of R2 v1's hypotheses on a given modification Y'.
-- source:
--   Kyprianou (2006), Chapter 10, Theorem 10.2 (Lamperti transformation); reverse-direction decomposition (stage S3) of Kyprianou.Ch10.Draft.result_10_2_reverse (card #2 of mission 18389c6b). Route 1 assembly for the R2 glue (r2-glue/LEFT_LIMIT_SCOPE.md §(e), MEASURABILITY_SCOPE.md §(e)): proves R2's conclusion from Y's hypotheses, bypassing R2 v1 (7dbe3cf4).

import Definitions.hex_e2.hex_ed.Def_Kyprianou_Ch10_DraftSourceBundle
set_option autoImplicit false
open Filter Set ProbabilityTheory MeasureTheory
open scoped NNReal ENNReal

theorem Kyprianou.Ch10.Draft.reverse_coupled_construction_from_y :
    ∀ (Ω : Type) (m : MeasurableSpace Ω),
      letI : MeasurableSpace Ω := m
      ∀ (Y : Kyprianou.Ch10.CSBPRaw Ω) (T : Kyprianou.Ch10.Mechanism.Parameters),
        Kyprianou.Ch10.HasBranching Y →
        Kyprianou.Ch10.HasPathMarkov Y →
        Kyprianou.Ch10.StageDPathwise.HasAlmostSureCadlag Y →
        Kyprianou.Ch10.HasIdentifiedMechanism Y T →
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
