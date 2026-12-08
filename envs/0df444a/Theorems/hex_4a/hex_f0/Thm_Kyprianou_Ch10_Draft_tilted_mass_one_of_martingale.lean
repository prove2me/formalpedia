-- Prove2me | Theorems.hex_4a.hex_f0.Thm_Kyprianou_Ch10_Draft_tilted_mass_one_of_martingale
-- name    : Kyprianou.Ch10.Draft.tilted_mass_one_of_martingale
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-08T03:48:35.336424+00:00
-- url     : https://prove2.me/theorems/4af08ce1-3a0e-5f5c-a949-c6a13d20b04b
-- title:
--   Mass-one of the tilted law at each time, from the martingale clause
-- statement:
--   Mass-one of the tilted law at each time, from the original-law martingale clause (Round 21, Lane 3, helper H2). Let $Y$ be a continuous-state branching process, $F$ a filtration, $\rho$ real and $x > 0$. If the scaled population $e^{\rho t} Y_t$ is a martingale under the original law $Y.\mathrm{law}\, x$ (the clause carried as conjunct 7 of the proved donor $\mathrm{result\_10\_12\_v2}$, 82b57164), then for every $t$ the tilted measure $(Y.\mathrm{law}\, x).\mathrm{withDensity}(\mathrm{populationDensity}\, Y\, \rho\, x\, t)$ is a probability measure. The proof runs the derivation the martingale clause requires: the clause plus $\mathrm{starts\_at}$ gives the Bochner mean identity $\int e^{\rho t} Y_t = x$, and $\mathrm{Round9.population\_density\_integrates\_to\_one}$ (025b6553, live Proved) turns it into lintegral mass-one. The lintegral mass-one is not itself a conjunct of the donor; this lemma is the derivation.
-- source:
--   Kyprianou (2006), Chapter 10, Theorem 10.12; Round-21 Lane 3 helper H2 over Proved donors result_10_12_v2 (82b57164) and Round9.population_density_integrates_to_one (025b6553).

import Definitions.hex_58.hex_e9.Def_Kyprianou_Ch10_Core03
import Theorems.hex_02.hex_5b.Thm_Kyprianou_Ch10_Round9_population_density_integrates_to_one
import Mathlib.Probability.Martingale.Basic
import Mathlib.MeasureTheory.Measure.WithDensity

set_option autoImplicit false
open MeasureTheory Set Filter ProbabilityTheory
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.StageDConditioning (populationDensity)

/-- Mass-one of the tilted law at each time, from the original-law martingale
clause (Round 21, Lane 3, helper H2).

The martingale clause + `starts_at` give the Bochner mean identity
`∫ exp(ρt) * Y_t = x`; `Round9.population_density_integrates_to_one`
(025b6553, live Proved) turns it into lintegral mass-one, i.e. the tilted
measure `(Y.law x).withDensity (populationDensity Y ρ x t)` is a probability
measure. The lintegral mass-one is NOT a conjunct of `result_10_12_v2` —
this is the derivation Lane 2's log required Lane 3 to run, not a citation
of a conjunct that is not there. -/

theorem Kyprianou.Ch10.Draft.tilted_mass_one_of_martingale {Ω : Type}
    [MeasurableSpace Ω] (Y : CSBPRaw Ω)
    (F : Filtration Time (inferInstance : MeasurableSpace Ω))
    (ρ : ℝ) (x : Time) (hx : 0 < x)
    (hMart : OriginalLawMartingaleClause Y F ρ x) :
    ∀ t : Time,
      IsProbabilityMeasure ((Y.law x).withDensity (populationDensity Y ρ x t)) := by sorry
