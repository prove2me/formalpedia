-- Prove2me | Theorems.hex_c0.hex_2f.Thm_Kyprianou_Ch06_WorkerC2_combinedMonotoneCountBaseFieldsMarksForMarkedExtension
-- name    : Kyprianou.Ch06.WorkerC2.combinedMonotoneCountBaseFieldsMarksForMarkedExtension
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-02T04:06:28.933833+00:00
-- url     : https://prove2.me/theorems/c02f3bf5-9825-5cfe-93bc-e51c2af032cf
-- title:
--   Combined monotone count with base fields and exponential marks
-- statement:
--   Combine the monotone right-locally constant maximum-contact count with the product exponential-mark extension and coarse stratified base fields: from a.s. finite contacts and a positive rate, obtain Nmono with exact ncard identity plus Q/pi/marks with Exp/IID/base-mark independence plus H with monotonicity, domination, completeness and count/mark measurability. Lets the f9e parent use one count and one extension for H/G/L and connects 38a8 and 556b toward f7d.
-- source:
--   Kyprianou (2006), Chapter 6, Theorem 6.7 irregular branch; E150 split: combine monotoneContactCountVersion route (38a8) with stratifiedBaseFieldsWithMarks (556b) so f9e parent saves dense+count lines and mission-link connects 556b.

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

theorem Kyprianou.Ch06.WorkerC2.combinedMonotoneCountBaseFieldsMarksForMarkedExtension
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (F : NNReal → MeasurableSpace Omega)
    (X : NNReal → Omega → Real)
    (hX : IsRealLevyProcess P X)
    (hF : IsFiltration F)
    (hComplete : ∀ (t : NNReal) (A : Set Omega), P A = 0 → @MeasurableSet Omega (F t) A)
    (hAdapted : ∀ t : NNReal, @Measurable Omega Real (F t) inferInstance (X t))
    (hFin' : ∀ᵐ w ∂P, ∀ t : NNReal, ((MaximumContactTimes X w) ∩ Set.Ioc 0 t).Finite)
    (lam : Real) (hl : 0 < lam) :
    ∃ (Nmono : NNReal → Omega → Nat) (OmegaExt : Type) (mExt : MeasurableSpace OmegaExt),
      letI : MeasurableSpace OmegaExt := mExt
      ∃ (Q : Measure OmegaExt) (pi : OmegaExt → Omega)
        (marks : Nat → OmegaExt → NNReal)
        (H : NNReal → Nat → MeasurableSpace OmegaExt),
        (∀ t, @Measurable Omega Nat (F t) inferInstance (Nmono t)) ∧
        (∀ w, Monotone (fun t => Nmono t w)) ∧
        (∀ᵐ w ∂P, ∀ t : NNReal, Nmono t w = ((MaximumContactTimes X w) ∩ Set.Ioc 0 t).ncard) ∧
        (∀ w t, ∀ᶠ u in nhdsWithin t (Set.Ici t), Nmono u w = Nmono t w) ∧
        IsProbabilityMeasure Q ∧ Q.IsComplete ∧ Measurable pi ∧ Measure.map pi Q = P ∧
        (∀ i, Measurable (marks i)) ∧
        (∀ (i : Nat) (t : NNReal), Q {z | t < marks i z} = ENNReal.ofReal (Real.exp (-lam * (t : Real)))) ∧
        (∀ (k : Nat) (A : Fin k → Set NNReal), (∀ i, MeasurableSet (A i)) → Q {z | ∀ i : Fin k, marks i z ∈ A i} = ∏ i : Fin k, Q {z | marks i z ∈ A i}) ∧
        (∀ (k : Nat) (A : Fin k → Set NNReal) (B : Set Omega), (∀ i, MeasurableSet (A i)) → MeasurableSet B → Q {z | pi z ∈ B ∧ (∀ i : Fin k, marks i z ∈ A i)} = P B * Q {z | ∀ i : Fin k, marks i z ∈ A i}) ∧
        (∀ j, Monotone (fun t => H t j)) ∧
        (∀ t, Monotone (H t)) ∧
        (∀ t j, H t j ≤ mExt) ∧
        (∀ t j (A : Set OmegaExt), Q A = 0 → @MeasurableSet OmegaExt (H t j) A) ∧
        (∀ t j, @Measurable OmegaExt Nat (H t j) inferInstance (fun z => Nmono t (pi z))) ∧
        (∀ t j i, i ≤ j → @Measurable OmegaExt NNReal (H t j) inferInstance (marks i)) := by sorry
