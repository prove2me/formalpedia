-- Prove2me | Theorems.hex_67.hex_18.Thm_linkedStoppedExcursionIntensityAndCouplingV8
-- name    : linkedStoppedExcursionIntensityAndCouplingV8
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T07:23:37.918596+00:00
-- url     : https://prove2.me/theorems/67180b88-6c00-5a7d-a68c-9423785beb0b
-- title:
--   linkedStoppedExcursionIntensityAndCouplingV8
-- statement:
--   Automatically extracted helper theorem linkedStoppedExcursionIntensityAndCouplingV8 from oversized parent candidate 87f89ccd209af7ef5e64ee808631e32829671d713b8e14ce1159cf8ac62fc072.
-- source:
--   candidate-decomposition:bb6645a7-4533-5be4-beda-a7c29f43bffd:87f89ccd209af7ef5e64ee808631e32829671d713b8e14ce1159cf8ac62fc072

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_db.hex_b0.Def_Kyprianou_Ch02_AbstractPoissonRandomMeasureV8
import Definitions.hex_4f.hex_4c.Def_SimpleExcursionConfiguration
import Mathlib.Probability.Independence.Basic
open MeasureTheory Set Filter ProbabilityTheory Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

theorem linkedStoppedExcursionIntensityAndCouplingV8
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
          P {w | actual w ∈ B}) :
    let E := ExcursionMarkV2
    let Einf : Set E := {z | excursionLifetimeV2 z = ⊤}
    let Marked := NNReal × E
    let State := Measure Marked × WithTop NNReal × Option E × Measure Marked
    let actual : Omega → WithTop NNReal × Option E × Measure Marked :=
      fun w => (life w, term w, config w)
    ∃ n : Measure E, SigmaFinite n ∧ MeasurableSet Einf ∧
      n Einf = ENNReal.ofReal q ∧
      ∃ (Q : Measure State) (hQ : IsProbabilityMeasure Q),
        @Kyprianou.Ch02.IsAbstractPoissonRandomMeasureCh02V8 State Marked inferInstance inferInstance Q hQ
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
