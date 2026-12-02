-- Prove2me | Theorems.hex_7c.hex_38.Thm_augmentedMarkedStateCouplingV5
-- name    : augmentedMarkedStateCouplingV5
-- status  : Open
-- author  : @WillR
-- created : 2026-12-02T18:05:39.83869+00:00
-- url     : https://prove2.me/theorems/7c382c78-95ca-5653-a889-eafacf1f31cf
-- title:
--   augmentedMarkedStateCouplingV5
-- statement:
--   Automatically extracted helper theorem augmentedMarkedStateCouplingV5 from oversized parent candidate ee2cf9d5029ea4a2043805223e349a989fd71d10bc7a3ef1d5c849669def41c8.
-- source:
--   candidate-decomposition:3e46aff2-fb51-5dc4-9ea6-247579b6ebc6:ee2cf9d5029ea4a2043805223e349a989fd71d10bc7a3ef1d5c849669def41c8

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_db.hex_b0.Def_Kyprianou_Ch02_AbstractPoissonRandomMeasureV8
import Definitions.hex_f1.hex_cd.Def_augmentedExcursionConfigurationV4
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch06 Set

theorem augmentedMarkedStateCouplingV5
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (life : Omega → WithTop NNReal) (term : Omega → Option ExcursionMarkV2)
    (config : Omega → Measure (NNReal × ExcursionMarkV2))
    (hLife : Measurable life) (hTerm : Measurable term) (hConfig : Measurable config)
    (q : Real) (hq : 0 ≤ q)
    (hSurv : ∀ s : NNReal, P {w | (s : WithTop NNReal) < life w} =
      ENNReal.ofReal (Real.exp (-q*(s : Real))))
    (hPoints : ∀ᵐ w ∂P, ∃ A : Set (NNReal × ExcursionMarkV2),
      A.Countable ∧ (∀ a ∈ A, 0 < a.1 ∧ (a.1 : WithTop NNReal) < life w ∧
        excursionLifetimeV2 a.2 ≠ ⊤) ∧
      (∀ a ∈ A, ∀ b ∈ A, a.1 = b.1 → a = b) ∧
      config w = Measure.sum (fun a : A => Measure.dirac a.val) ∧
      (∀ H δ : NNReal, (H : WithTop NNReal) < life w → 0 < δ →
        {a ∈ A | a.1 ≤ H ∧ (δ : WithTop NNReal) ≤ excursionLifetimeV2 a.2}.Finite))
    (hTerminal : ∀ᵐ w ∂P, if life w = ⊤ then term w = none else
      ∃ m : ExcursionMarkV2, term w = some m ∧ excursionLifetimeV2 m = ⊤)
    (hReg :
      let actual : Omega → WithTop NNReal × Option ExcursionMarkV2 × Measure (NNReal × ExcursionMarkV2) :=
      fun w => (life w, term w, config w)
    let prior (s : NNReal) (w : Omega) :=
      (config w).restrict {a : NNReal × ExcursionMarkV2 | a.1 ≤ s}
    let tail (s : NNReal) (w : Omega) :
        WithTop NNReal × Option ExcursionMarkV2 × Measure (NNReal × ExcursionMarkV2) :=
      (if life w = ⊤ then ⊤ else ((life w).untopD 0-s : NNReal),
        term w, ((config w).restrict {a : NNReal × ExcursionMarkV2 | s < a.1}).map
          (fun a => (a.1-s,a.2)))
    ∀ (s : NNReal) (A : Set (Measure (NNReal × ExcursionMarkV2)))
      (B : Set (WithTop NNReal × Option ExcursionMarkV2 × Measure (NNReal × ExcursionMarkV2))),
      MeasurableSet A → MeasurableSet B →
      P {w | (s : WithTop NNReal) < life w ∧ prior s w ∈ A ∧ tail s w ∈ B} =
        P {w | (s : WithTop NNReal) < life w ∧ prior s w ∈ A} *
          P {w | actual w ∈ B})
    (n : Measure ExcursionMarkV2)
    (hn : SigmaFinite n)
    (hEinf : MeasurableSet {z : ExcursionMarkV2 | excursionLifetimeV2 z = ⊤})
    (hMass : n {z : ExcursionMarkV2 | excursionLifetimeV2 z = ⊤} = ENNReal.ofReal q)
    (hPRM : Kyprianou.Ch02.IsAbstractPoissonRandomMeasureCh02V8 P
      ((Measure.map Real.toNNReal (volume.restrict (Set.Ici (0 : Real)))).prod n)
      (augmentedExcursionConfigurationV4 life term config)):
    let E := ExcursionMarkV2
    let Marked := NNReal × E
    let State := Measure Marked × WithTop NNReal × Option E × Measure Marked
    let actual : Omega → WithTop NNReal × Option E × Measure Marked :=
      fun w => (life w, term w, config w)
    ∃ (Q : Measure State) (hQ : IsProbabilityMeasure Q),
        @Kyprianou.Ch02.IsAbstractPoissonRandomMeasureCh02V8 State Marked _ _ Q hQ
          ((Measure.map Real.toNNReal (volume.restrict (Set.Ici (0 : Real)))).prod n) (fun z => z.1) ∧
        (∀ᵐ z ∂Q, ∃ A : Set Marked,
          A.Countable ∧ (∀ a ∈ A, 0 < a.1) ∧
          (∀ a ∈ A, ∀ b ∈ A, a.1 = b.1 → a = b) ∧
          z.1 = Measure.sum (fun a : A => Measure.dirac a.val) ∧
          z.2.2.2 = z.1.restrict {a : Marked | (a.1 : WithTop NNReal) < z.2.1} ∧
          (if z.2.1 = ⊤ then z.2.2.1 = none ∧ ∀ a ∈ A, excursionLifetimeV2 a.2 ≠ ⊤
           else ∃ m : E, z.2.2.1 = some m ∧ (z.2.1.untopD 0,m) ∈ A ∧
             excursionLifetimeV2 m = ⊤ ∧
             ∀ a ∈ A, excursionLifetimeV2 a.2 = ⊤ → z.2.1 ≤ (a.1 : WithTop NNReal))) ∧
        Measure.map actual P = Measure.map (fun z : State => z.2) Q := by sorry
