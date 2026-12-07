-- Prove2me | Theorems.hex_5c.hex_ce.Thm_Kyprianou_Ch10_Round9_population_density_measurable
-- name    : Kyprianou.Ch10.Round9.population_density_measurable
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-06T13:12:49.66738+00:00
-- url     : https://prove2.me/theorems/5cce8e4a-2543-51b8-94c3-35bd5a8e3a95
-- title:
--   The population Doob density is measurable and defines the tilted law
-- statement:
--   The population Doob h-transform density of the conditioned Chapter 10 population is measurable, and the tilted law it defines is exactly the with-density measure against the original law. This is the population analogue of the published Bridges card for the Levy density, and it is the ingredient that the Theorem 10.12 conditioning certificate and the Lemma 10.13 size-biased immigration certificate both need.
-- source:
--   Kyprianou (2006), Chapter 10, Theorem 10.12 and Lemma 10.13 ingredient

import Definitions.hex_58.hex_e9.Def_Kyprianou_Ch10_Core03
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Measure.WithDensity

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal

/-- The population Doob h-transform density is measurable, and the tilted law it
defines is the with-density measure.

This is the population analogue of the published
`Kyprianou.Ch10.Bridges.conditionedAliveDensityMeasurable`, which states the same
pair of facts for the Levy density. The population version has never been published:
the Grey and Bridges modules supply the Levy side, and every card that mentions the
population density stops before this step.

It is the missing ingredient for the `C.tilted A = ∫ populationDensity` conjunct of
`certTheorem10_12`, and for the `IsPopulationConditioning` conjunct of
`certLemma10_13`, both of which are open obligations of the Chapter 10 mission. -/

theorem Kyprianou.Ch10.Round9.population_density_measurable :
    ∀ {Ω : Type*} [MeasurableSpace Ω]
      (Y : Kyprianou.Ch10.CSBPRaw Ω) (ρ : ℝ) (x t : Kyprianou.Ch10.Time),
      Measurable (Kyprianou.Ch10.StageDConditioning.populationDensity Y ρ x t) ∧
        ∀ A : Set Ω, MeasurableSet A →
          (Y.law x).withDensity
              (Kyprianou.Ch10.StageDConditioning.populationDensity Y ρ x t) A =
            ∫⁻ ω in A,
              Kyprianou.Ch10.StageDConditioning.populationDensity Y ρ x t ω ∂ Y.law x := by
  sorry
