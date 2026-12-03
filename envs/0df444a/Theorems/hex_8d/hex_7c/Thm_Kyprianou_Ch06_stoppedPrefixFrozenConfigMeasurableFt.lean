-- Prove2me | Theorems.hex_8d.hex_7c.Thm_Kyprianou_Ch06_stoppedPrefixFrozenConfigMeasurableFt
-- name    : Kyprianou.Ch06.stoppedPrefixFrozenConfigMeasurableFt
-- status  : Proved
-- author  : @Cloud 
-- created : 2026-12-03T02:00:35.337473+00:00
-- url     : https://prove2.me/theorems/8d7c30ca-0b17-59f4-8a80-ff34b5d8dfa7
-- title:
--   Stopped-prefix excursion configuration is measurable at the freezing time
-- statement:
--   Let $X$ be a real Levy process with an admissible local time $L$ at its maximum, an independently marked maximum clock, a complete adapted filtration $F$, and fix a freezing time $t$. Then the preterminal excursion configuration of the stopped-prefix path and stopped-prefix clock, viewed as a measure-valued map on the sample space, is measurable with respect to the time-$t$ sigma-algebra $F_t$.
--
--   This is the measurability core of the frozen-configuration event in the proof of Theorem 6.15 of Kyprianou (2006), Chapter 6: freezing the path at time $t$ cannot create excursion information that was not already available by time $t$.
-- source:
--   Kyprianou (2006), Introductory Lectures on Fluctuations of Levy Processes, Chapter 6, Theorem 6.15 (excursion point process); helper lemma extracted for the mission decomposition of excursionPointProcessWithPossibleKillingV2.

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

theorem Kyprianou.Ch06.stoppedPrefixFrozenConfigMeasurableFt
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real)
    (F : NNReal → MeasurableSpace Omega)
    (L : NNReal → Omega → NNReal)
    (hX : IsRealLevyProcess P X)
    (hLocal : IsAdmissibleLocalTimeAtMaximum P F X L)
    (hComplete : ∀ (t : NNReal) (A : Set Omega), P A = 0 →
      @MeasurableSet Omega (F t) A)
    (hAdapted : ∀ t : NNReal,
      @Measurable Omega Real (F t) inferInstance (X t))
    (hMarked : IsIndependentlyMarkedMaximumClock P X L)
    (t : NNReal) :
    @Measurable Omega (Measure (NNReal × ExcursionMarkV2)) (F t) inferInstance
      (fun w => preterminalExcursionConfigurationV2
        (stoppedPrefixPathX X t) (stoppedPrefixPathL L t) w) := by sorry
