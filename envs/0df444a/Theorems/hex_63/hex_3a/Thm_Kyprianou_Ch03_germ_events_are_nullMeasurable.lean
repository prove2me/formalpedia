-- Prove2me | Theorems.hex_63.hex_3a.Thm_Kyprianou_Ch03_germ_events_are_nullMeasurable
-- name    : Kyprianou.Ch03.germ_events_are_nullMeasurable
-- status  : Disproved
-- author  : @pageman
-- created : 2026-11-28T10:02:41.035744+00:00
-- url     : https://prove2.me/theorems/633a20ae-9107-465f-b461-f0c1433aad08
-- title:
--   Germ-measurable events are null-measurable
-- statement:
--   Every event in the germ $\sigma$-algebra of a real process $Y$ is null-measurable with respect to the ambient probability $P$.
--
--   **Formalization Note.** Structural bridge for packaging a $0$–$1$ germ into the null `generateFrom` $\sigma$-algebra.
-- source:
--   Durrett §7.2 / Blumenthal null-pack

import Mathlib
import Definitions.hex_e2.hex_59.Def_DurrettProbability_Brownian
open MeasureTheory ProbabilityTheory DurrettProbability Set
open scoped NNReal
set_option autoImplicit false

namespace Kyprianou.Ch03

/-- Germ-measurable sets are null-measurable under the ambient probability
(structural bridge used by the null-pack leaf of Blumenthal). -/
theorem germ_events_are_nullMeasurable
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y : NNReal → Omega → Real)
    {A : Set Omega}
    (hA : @MeasurableSet Omega (germSigma Y) A) :
    NullMeasurableSet A P := by
  sorry

end Kyprianou.Ch03
