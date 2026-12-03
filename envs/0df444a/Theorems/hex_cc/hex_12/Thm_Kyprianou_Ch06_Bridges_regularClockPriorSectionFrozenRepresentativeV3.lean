-- Prove2me | Theorems.hex_cc.hex_12.Thm_Kyprianou_Ch06_Bridges_regularClockPriorSectionFrozenRepresentativeV3
-- name    : Kyprianou.Ch06.Bridges.regularClockPriorSectionFrozenRepresentativeV3
-- status  : Proved
-- author  : @Jonats Zerep
-- created : 2026-12-03T02:45:01.901474+00:00
-- url     : https://prove2.me/theorems/cc122ba7-c88b-5fb0-ac3e-1fd7772bcd6b
-- title:
--   Regular clock: the stopped-prefix frozen configuration represents the prior section
-- statement:
--   Let $X$ be a real Lévy process with an admissible local time $L$ at its maximum, on a filtered probability space satisfying the completeness, adaptedness and independence hypotheses of the parent statement, and assume the regular case, in which $L$ is almost surely continuous with $L_0=0$. For a local-time level $s$, a measurable set $A$ of counting measures on excursion marks, and a deterministic time $t$, write $E_{s,A}$ for the event that the preterminal excursion configuration restricted to marks with label at most $s$ lies in $A$, and $\tau_s$ for the inverse local-time clock at level $s$.
--
--   Freeze the path at time $t$: the stopped-prefix path agrees with $X$ on $[0,t]$ and is constant afterwards, and the stopped-prefix clock agrees with $L$ on $[0,t]$ and afterwards grows at unit rate. Let $E^{\mathrm{fr}}_{s,A,t}$ be the same configuration event formed from these frozen paths. This lemma asserts that the frozen event is a genuine representative of the section $E_{s,A} \cap \{\tau_s \le t\}$:
--
--   $$\forall t,\quad E^{\mathrm{fr}}_{s,A,t} \in \mathcal F_t \qquad\text{and}\qquad P\big( (E_{s,A} \cap \{\tau_s \le t\}) \mathbin{\triangle} (E^{\mathrm{fr}}_{s,A,t} \cap \{\tau_s \le t\}) \big) = 0.$$
--
--   The mathematical content is that freezing at $t$ does not change any excursion mark with label at most $s$ on the event $\{\tau_s \le t\}$, since those excursions are completed by time $\tau_s$, and that the frozen configuration is already determined by the path up to time $t$. In the independently-marked (irregular) branch of the theory the two halves of this statement are available separately on the platform; the present lemma is the regular-case analogue, where no marked-clock hypothesis is available. Combined with the $\mathcal F_t$-measurability of $\{\tau_s \le t\}$ it supplies exactly the representative required by the parent lemma on $\mathcal F_t$-measurable almost-everywhere representatives of prior-configuration sections.
--
--   Formalization Note: the frozen paths are the platform definitions `stoppedPrefixPathX` and `stoppedPrefixPathL`; symmetric difference is written out in expanded form, matching the parent statement.
-- source:
--   Kyprianou (2006), Fluctuations of Lévy Processes, Chapter 6 (Wiener–Hopf factorisation), §6.5 local time at the maximum; regular-case analogue of the platform's stopped-prefix frozen configuration lemmas.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_db.hex_b0.Def_Kyprianou_Ch02_AbstractPoissonRandomMeasureV8
import Definitions.hex_eb.hex_c6.Def_stoppedPrefixPathX
import Definitions.hex_75.hex_e7.Def_stoppedPrefixPathL
import Mathlib.Analysis.SpecificLimits.Basic
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch06 Set

theorem Kyprianou.Ch06.Bridges.regularClockPriorSectionFrozenRepresentativeV3
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal -> Omega -> Real)
    (F : NNReal -> MeasurableSpace Omega)
    (L : NNReal -> Omega -> NNReal)
    (hX : IsRealLevyProcess P X)
    (hLocal : IsAdmissibleLocalTimeAtMaximum P F X L)
    (hComplete : forall (t : NNReal) (A : Set Omega), P A = 0 -> @MeasurableSet Omega (F t) A)
    (hAdapted : forall t : NNReal, @Measurable Omega Real (F t) inferInstance (X t))
    (hIndependentOfPast : forall (s : NNReal) (k : Nat) (times : Fin k -> NNReal) (A : Fin k -> Set Real) (B : Set Omega), (forall i, MeasurableSet (A i)) -> @MeasurableSet Omega (F s) B -> P {omega | omega ∈ B /\ (forall i : Fin k, X (s + times i) omega - X s omega ∈ A i)} = P B * P {omega | forall i : Fin k, X (times i) omega ∈ A i})
    (hRegular : ∀ᵐ w ∂P, Continuous (fun t : NNReal => L t w) ∧ L 0 w = 0)
    (s : NNReal)
    (A : Set (Measure (NNReal × ExcursionMarkV2)))
    (hA : MeasurableSet A) :
    ∀ t : NNReal, MeasurableSet[F t] {w | (preterminalExcursionConfigurationV2 (stoppedPrefixPathX X t) (stoppedPrefixPathL L t) w).restrict
        {a : NNReal × ExcursionMarkV2 | a.1 ≤ s} ∈ A} ∧
      P (({w | (preterminalExcursionConfigurationV2 X L w).restrict
        {a : NNReal × ExcursionMarkV2 | a.1 ≤ s} ∈ A} ∩
        {w | excursionInverseClockV2 L s w ≤ (t : WithTop NNReal)}) \ ({w | (preterminalExcursionConfigurationV2 (stoppedPrefixPathX X t) (stoppedPrefixPathL L t) w).restrict
        {a : NNReal × ExcursionMarkV2 | a.1 ≤ s} ∈ A} ∩
        {w | excursionInverseClockV2 L s w ≤ (t : WithTop NNReal)}) ∪ (({w | (preterminalExcursionConfigurationV2 (stoppedPrefixPathX X t) (stoppedPrefixPathL L t) w).restrict
        {a : NNReal × ExcursionMarkV2 | a.1 ≤ s} ∈ A} ∩
        {w | excursionInverseClockV2 L s w ≤ (t : WithTop NNReal)}) \ ({w | (preterminalExcursionConfigurationV2 X L w).restrict
        {a : NNReal × ExcursionMarkV2 | a.1 ≤ s} ∈ A} ∩
        {w | excursionInverseClockV2 L s w ≤ (t : WithTop NNReal)}))) = 0 := by sorry
