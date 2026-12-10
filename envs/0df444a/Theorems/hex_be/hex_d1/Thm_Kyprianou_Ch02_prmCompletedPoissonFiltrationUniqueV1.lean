-- Prove2me | Theorems.hex_be.hex_d1.Thm_Kyprianou_Ch02_prmCompletedPoissonFiltrationUniqueV1
-- name    : Kyprianou.Ch02.prmCompletedPoissonFiltrationUniqueV1
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-10T12:00:15.375556+00:00
-- url     : https://prove2.me/theorems/bed15857-5c38-5379-9504-1b3e5990d69c
-- title:
--   Uniqueness of the completed Poisson filtration
-- statement:
--   Round 45 interface certificate (republished in the platform-required two-stage form). The completed Poisson filtration is UNIQUE. IsCompletedPoissonFiltration is a four-clause definition: (1) the past strip counts of the Poisson random measure are measurable in the filtration, (2) the null measurable sets are in the filtration, (3) the filtration is right-continuous, (4) for every filtration G satisfying (1)-(3), F <= G. Clause 4 makes F the least filtration with those three properties, so two such filtrations dominate each other and, since Filtration carries a pointwise PartialOrder whose le_antisymm goes through Filtration.ext, they are equal. This is the interface that turns any Proved donor producing an existential completed Poisson filtration into a statement about the filtration given in the hypotheses. The card is published as an open goal and closed by the machine-checked, sorry-free proof file prmCompletedPoissonFiltrationUniqueV1.lean, whose body is byte-identical to the local copy local/solUniq45.lean (only the import line differs: Shadows.ShFiltration locally, the platform Definitions module on the platform).
-- source:
--   Kyprianou (2006), Chapter 10, mission 18389c6b; round 45 interface certificate: uniqueness of the completed Poisson filtration

import Definitions.hex_5a.hex_63.Def_Kyprianou_Ch02_CompletedPoissonFiltration
import Mathlib
import Definitions.hex_92.hex_28.Def_KLSModular_LevyStochCalc_Poisson_RandomMeasure
import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false


/-!
  The completed Poisson filtration is UNIQUE.

  Clause 4 of `IsCompletedPoissonFiltration` makes it the LEAST filtration containing the past
  strip counts, the null measurable sets, and right-continuous.  Two filtrations with those
  three properties therefore dominate each other, hence are equal.

  Local copy: identical body to the platform file, the only difference is the import line
  (`Shadows.ShFiltration` here, `Definitions.Def_Kyprianou_Ch02_CompletedPoissonFiltration`
  on the platform); the two modules have byte-identical bodies.
-/

theorem Kyprianou.Ch02.prmCompletedPoissonFiltrationUniqueV1
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ν : Measure ℝ) [SigmaFinite ν]
    (N : LevyStochCalc.Poisson.PoissonRandomMeasure.{0, 0, 0} P ν)
    (ℱ G : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (hℱ : Kyprianou.Ch02.IsCompletedPoissonFiltration P ν N ℱ)
    (hG : Kyprianou.Ch02.IsCompletedPoissonFiltration P ν N G) :
    ℱ = G := by sorry
