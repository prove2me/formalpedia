-- Prove2me | Theorems.hex_87.hex_56.Thm_Kyprianou_Ch06_WorkerC2_markedFiltrationStratifiedOnlyV1
-- name    : Kyprianou.Ch06.WorkerC2.markedFiltrationStratifiedOnlyV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-02T06:46:49.784095+00:00
-- url     : https://prove2.me/theorems/87564ba2-7853-54eb-a063-6239540559da
-- title:
--   Stratified filtration for marked clock (filtration part only)
-- statement:
--   Filtration-only split of the partial marked bridge $451a$: from base fields $H$, count $Nmono\circ\pi$ and marks, build the stratified $G$ via Proved $efbf$. No RC envelope, pullback, suffix or future laws; those are separate children. Imports Proved $efbf$ to stay on the main graph.
-- source:
--   Kyprianou (2006), Chapter 6, Theorem 6.7 irregular branch; filtration split of 451aeb5b. Direct application of countStratifiedFiltration efbfc09c.

import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.RingTheory.FilteredAlgebra.Basic
import Definitions.hex_32.hex_d4.Def_Kyprianou_Ch06_RegularityAtFirstEntrance
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch06

theorem Kyprianou.Ch06.WorkerC2.markedFiltrationStratifiedOnlyV1
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (F : NNReal → MeasurableSpace Omega)
    (X : NNReal → Omega → Real)
    (hX : IsRealLevyProcess P X)
    (hF : IsFiltration F ∧ IsRightContinuousFiltration F)
    (hComplete : ∀ (t : NNReal) (A : Set Omega), P A = 0 → @MeasurableSet Omega (F t) A)
    (hAdapted : ∀ t : NNReal, @Measurable Omega Real (F t) inferInstance (X t))
    (hIndependentOfPast : ∀ (s : NNReal) (k : Nat) (times : Fin k → NNReal) (A : Fin k → Set Real) (B : Set Omega), (∀ i, MeasurableSet (A i)) → @MeasurableSet Omega (F s) B → P {omega | omega ∈ B ∧ (∀ i : Fin k, X (s + times i) omega - X s omega ∈ A i)} = P B * P {omega | ∀ i : Fin k, X (times i) omega ∈ A i})
    (hirreg : IsIrregularFor P X 0 (Set.Ici 0))
    (lam : Real) (hl : 0 < lam)
    (Nmono : NNReal → Omega → Nat)
    (hNmono : ∀ w, Monotone (fun t => Nmono t w))
    (OmegaExt : Type) (mExt : MeasurableSpace OmegaExt)
    (Q : Measure OmegaExt) (pi : OmegaExt → Omega)
    (marks : Nat → OmegaExt → NNReal)
    (H : NNReal → Nat → MeasurableSpace OmegaExt)
    (hQprob : IsProbabilityMeasure Q) (hQcomp : Q.IsComplete)
    (hHmono : ∀ j, Monotone (fun t => H t j)) (hJmono : ∀ t, Monotone (H t))
    (hHle : ∀ t j, H t j ≤ mExt)
    (hHnull : ∀ t j (A : Set OmegaExt), Q A = 0 → @MeasurableSet OmegaExt (H t j) A)
    (hHN : ∀ t j, @Measurable OmegaExt Nat (H t j) inferInstance (fun z => Nmono t (pi z)))
    (hHM : ∀ t j i, i ≤ j → @Measurable OmegaExt NNReal (H t j) inferInstance (marks i)) :
    ∃ (G : NNReal → MeasurableSpace OmegaExt),
      IsFiltration G ∧
      (∀ t A, Q A = 0 → @MeasurableSet OmegaExt (G t) A) ∧
      (∀ t, H t 0 ≤ G t) ∧
      (∀ t i A, MeasurableSet A → @MeasurableSet OmegaExt (G t) {z | i ≤ (fun t z => Nmono t (pi z)) t z ∧ marks i z ∈ A}) ∧
      (∀ t, @Measurable OmegaExt NNReal (G t) inferInstance (fun z => ∑ i ∈ Finset.range ((fun t z => Nmono t (pi z)) t z + 1), marks i z)) ∧
      (∀ t B, @MeasurableSet OmegaExt (G t) B → ∀ j, @MeasurableSet OmegaExt (H t j) (B ∩ {z | (fun t z => Nmono t (pi z)) t z = j})) := by sorry
