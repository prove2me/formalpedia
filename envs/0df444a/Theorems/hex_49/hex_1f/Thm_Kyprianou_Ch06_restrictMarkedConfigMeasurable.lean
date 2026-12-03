-- Prove2me | Theorems.hex_49.hex_1f.Thm_Kyprianou_Ch06_restrictMarkedConfigMeasurable
-- name    : Kyprianou.Ch06.restrictMarkedConfigMeasurable
-- status  : Proved
-- author  : @Cloud 
-- created : 2026-12-03T02:00:34.7907+00:00
-- url     : https://prove2.me/theorems/491f9ec6-0824-5897-b1fc-2ca625943436
-- title:
--   Restriction of a measure-valued configuration to a time band preserves measurability
-- statement:
--   Let $\mu$ be a measurable measure-valued configuration of marked excursions, measurable with respect to a sigma-algebra $G$ on the sample space, and fix a local-time level $s$. Then the restricted configuration $w \mapsto \mu(w)$ restricted to the time band $\{a : a_1 \le s\}$ is again $G$-measurable.
--
--   Restriction to a fixed measurable band is a measurable operation on the Giry sigma-algebra of measures, so it transports measurability of any excursion configuration. This is used in the proof of Theorem 6.15 of Kyprianou (2006), Chapter 6.
-- source:
--   Kyprianou (2006), Introductory Lectures on Fluctuations of Levy Processes, Chapter 6, Theorem 6.15 (excursion point process); general measurability-of-restriction helper.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_db.hex_b0.Def_Kyprianou_Ch02_AbstractPoissonRandomMeasureV8
import Definitions.hex_3f.hex_dc.Def_Kyprianou_Ch06_ContinuousLocalTimeAtMaximum
import Definitions.hex_eb.hex_c6.Def_stoppedPrefixPathX
import Definitions.hex_75.hex_e7.Def_stoppedPrefixPathL
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch06 Set

theorem Kyprianou.Ch06.restrictMarkedConfigMeasurable
    {Omega : Type} [MeasurableSpace Omega]
    (G : MeasurableSpace Omega)
    (mu : Omega → Measure (NNReal × ExcursionMarkV2))
    (hmu : @Measurable Omega (Measure (NNReal × ExcursionMarkV2)) G inferInstance mu)
    (s : NNReal) :
    @Measurable Omega (Measure (NNReal × ExcursionMarkV2)) G inferInstance
      (fun w => (mu w).restrict {a : NNReal × ExcursionMarkV2 | a.1 ≤ s}) := by sorry
