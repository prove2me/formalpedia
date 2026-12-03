-- Prove2me | Theorems.hex_65.hex_1d.Thm_augmentedMarkedStateSupportV5
-- name    : augmentedMarkedStateSupportV5
-- status  : Open
-- author  : @WillR
-- created : 2026-12-02T19:09:45.691223+00:00
-- url     : https://prove2.me/theorems/651d8a7d-e71a-5266-b9c6-a16d7e022b1d
-- title:
--   augmentedMarkedStateSupportV5
-- statement:
--   Automatically extracted helper theorem augmentedMarkedStateSupportV5 from oversized parent candidate 5e9c00c6f27a8e31f66839e5b715649fcddb56397db14fbc45e02d7e2444ad58.
-- source:
--   candidate-decomposition:7c382c78-95ca-5653-a889-eafacf1f31cf:5e9c00c6f27a8e31f66839e5b715649fcddb56397db14fbc45e02d7e2444ad58

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_db.hex_b0.Def_Kyprianou_Ch02_AbstractPoissonRandomMeasureV8
import Definitions.hex_f1.hex_cd.Def_augmentedExcursionConfigurationV4
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch06 Set

theorem augmentedMarkedStateSupportV5
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (life : Omega → WithTop NNReal) (term : Omega → Option ExcursionMarkV2)
    (config : Omega → Measure (NNReal × ExcursionMarkV2))
    (hLife : Measurable life) (hTerm : Measurable term)
    (hConfig : Measurable config)
    (hPoints : ∀ᵐ w ∂P, ∃ A : Set (NNReal × ExcursionMarkV2),
      A.Countable ∧ (∀ a ∈ A, 0 < a.1 ∧ (a.1 : WithTop NNReal) < life w ∧
        excursionLifetimeV2 a.2 ≠ ⊤) ∧
      (∀ a ∈ A, ∀ b ∈ A, a.1 = b.1 → a = b) ∧
      config w = Measure.sum (fun a : A => Measure.dirac a.val) ∧
      (∀ H δ : NNReal, (H : WithTop NNReal) < life w → 0 < δ →
        {a ∈ A | a.1 ≤ H ∧ (δ : WithTop NNReal) ≤ excursionLifetimeV2 a.2}.Finite))
    (hTerminal : ∀ᵐ w ∂P, if life w = ⊤ then term w = none else
      ∃ m : ExcursionMarkV2, term w = some m ∧ excursionLifetimeV2 m = ⊤) :
    let Marked := NNReal × ExcursionMarkV2
    let State := Measure Marked × WithTop NNReal × Option ExcursionMarkV2 × Measure Marked
    ∀ᵐ z ∂Measure.map
      (fun w => (augmentedExcursionConfigurationV4 life term config w,
        life w, term w, config w)) P,
      ∃ A : Set Marked,
        A.Countable ∧ (∀ a ∈ A, 0 < a.1) ∧
        (∀ a ∈ A, ∀ b ∈ A, a.1 = b.1 → a = b) ∧
        z.1 = Measure.sum (fun a : A => Measure.dirac a.val) ∧
        z.2.2.2 = z.1.restrict {a : Marked | (a.1 : WithTop NNReal) < z.2.1} ∧
        (if z.2.1 = ⊤ then z.2.2.1 = none ∧ ∀ a ∈ A, excursionLifetimeV2 a.2 ≠ ⊤
         else ∃ m : ExcursionMarkV2, z.2.2.1 = some m ∧ (z.2.1.untopD 0,m) ∈ A ∧
           excursionLifetimeV2 m = ⊤ ∧
           ∀ a ∈ A, excursionLifetimeV2 a.2 = ⊤ → z.2.1 ≤ (a.1 : WithTop NNReal)) := by sorry
