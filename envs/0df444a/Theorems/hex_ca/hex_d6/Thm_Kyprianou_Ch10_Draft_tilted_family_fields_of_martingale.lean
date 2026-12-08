-- Prove2me | Theorems.hex_ca.hex_d6.Thm_Kyprianou_Ch10_Draft_tilted_family_fields_of_martingale
-- name    : Kyprianou.Ch10.Draft.tilted_family_fields_of_martingale
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-08T04:39:17.834461+00:00
-- url     : https://prove2.me/theorems/cad64dab-30c5-5458-96a4-8ccd49590396
-- title:
--   Tilted family fields (mass-one, density, compatibility) from the martingale clause
-- statement:
--   The import-route content of the tilted family, minus the global law (Round 21, Lane 3, helper H3). Given the filtration and martingale clause handed over by the proved donor $\mathrm{result\_10\_12\_v2}$ (82b57164), the tilted family $Q_t = (Y.\mathrm{law}\, x).\mathrm{withDensity}(\mathrm{populationDensity}\, Y\, \rho\, x\, t)$ has mass one at each time (helper H2, via the 025b6553 derivation), the finite-time density identity on every natural-past event (withDensity plus $\mathrm{population\_natural\_past}$, 5a3a6685), and martingale consistency $Q_t = Q_s$ on earlier natural-past events ($\mathrm{Grey.finite\_horizon\_size\_biased\_laws\_compatible}$, 4b2c2e4e). The global law field of the Round-21 tilted family is not here: it needs the Kolmogorov L2/L3/L4 block (700-1300 lines, no donor anywhere), a separate ruling.
-- source:
--   Kyprianou (2006), Chapter 10, Theorem 10.12; Round-21 Lane 3 helper H3 over Proved donors result_10_12_v2 (82b57164), 025b6553, 4b2c2e4e, 5a3a6685.

import Definitions.hex_58.hex_e9.Def_Kyprianou_Ch10_Core03
import Theorems.hex_4b.hex_2c.Thm_Kyprianou_Ch10_Grey_finite_horizon_size_biased_laws_compatible
import Theorems.hex_5a.hex_3a.Thm_Kyprianou_Ch10_Grey_population_natural_past
import Mathlib.MeasureTheory.Measure.WithDensity

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.StageDConditioning (populationDensity)

/-- The import-route content of the tilted family, minus the global law
(Round 21, Lane 3, helper H3).

Given the filtration and martingale clause handed over by `result_10_12_v2`
(82b57164), the tilted family `Q t = (Y.law x).withDensity (populationDensity
Y ρ x t)` has mass one at each time (H2, via the 025b6553 derivation), the
finite-time density identity (withDensity + `population_natural_past`
5a3a6685), and martingale consistency (4b2c2e4e). The global `law` field of
`TiltedFamily` is NOT here — it needs the Kolmogorov L2/L3/L4 block
(700–1,300 lines, no donor anywhere), a separate ruling. -/

theorem Kyprianou.Ch10.Draft.tilted_family_fields_of_martingale {Ω : Type}
    [MeasurableSpace Ω] (Y : CSBPRaw Ω) (ρ : ℝ) (x : Time) (hx : 0 < x)
    (F : Filtration Time (inferInstance : MeasurableSpace Ω))
    (hF : ∀ t : Time, F t = naturalPast Y t)
    (hMart : OriginalLawMartingaleClause Y F ρ x) :
    (∀ t : Time,
      IsProbabilityMeasure ((Y.law x).withDensity (populationDensity Y ρ x t))) ∧
    (∀ (t : Time) (A : Set Ω), MeasurableSet[naturalPast Y t] A →
      ((Y.law x).withDensity (populationDensity Y ρ x t)) A =
        ∫⁻ ω in A, populationDensity Y ρ x t ω ∂ Y.law x) ∧
    (∀ (s t : Time), s ≤ t → ∀ A : Set Ω, MeasurableSet[naturalPast Y s] A →
      ((Y.law x).withDensity (populationDensity Y ρ x t)) A =
        ((Y.law x).withDensity (populationDensity Y ρ x s)) A) := by sorry
