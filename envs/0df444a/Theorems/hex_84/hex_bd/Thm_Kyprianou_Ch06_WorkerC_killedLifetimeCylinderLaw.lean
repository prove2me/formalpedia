-- Prove2me | Theorems.hex_84.hex_bd.Thm_Kyprianou_Ch06_WorkerC_killedLifetimeCylinderLaw
-- name    : Kyprianou.Ch06.WorkerC.killedLifetimeCylinderLaw
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T19:36:17.878877+00:00
-- url     : https://prove2.me/theorems/84bd396e-ec08-576c-8305-a3e9ab27451e
-- title:
--   Joint killed lifetime finite-dimensional law
-- statement:
--   Under survival-tail regeneration and consistent normalised horizon coordinate laws, the full joint killed finite-dimensional cylinder law with lifetime equals that of independent lifetime and unkilled coordinate law.
-- source:
--   Kyprianou Chapter 6 Worker C: killed ladder representation

import Theorems.hex_a5.hex_f1.Thm_Kyprianou_Ch06_WorkerC_jointSurvivalRectangle
import Mathlib.MeasureTheory.Measure.Prod
import Definitions.hex_c3.hex_a8.Def_Kyprianou_Ch06_BivariateSubordinator
import Mathlib.Probability.Process.FiniteDimensionalLaws
open MeasureTheory Set Filter
open scoped NNReal ENNReal
set_option autoImplicit false

/-- Joint finite-dimensional killed-coordinate laws are obtained by
partitioning lifetimes according to exactly which queried levels survive. -/

theorem Kyprianou.Ch06.WorkerC.killedLifetimeCylinderLaw {Omega : Type} [m : MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (F : NNReal → MeasurableSpace Omega) (hF : Monotone F) (hFm : ∀ t, F t ≤ m)
    (T : Omega → NNReal) (hT : Measurable T)
    (hT0 : ∀ᵐ w ∂P, 0 < T w)
    (hPos : ∀ t : NNReal, P {w | t < T w} ≠ 0)
    (hTail : ∀ s t : NNReal, s ≤ t → ∀ D : Set Omega,
      @MeasurableSet Omega (F s) D →
      P (D ∩ {w | t < T w}) = P (D ∩ {w | s < T w}) * P {w | t-s < T w})
    (Y : NNReal → Omega → NNReal × NNReal)
    (hY : ∀ t, @Measurable Omega (NNReal × NNReal) (F t) inferInstance (Y t))
    (Q : Measure (NNReal → NNReal × NNReal)) [IsProbabilityMeasure Q]
    (hLaw : ∀ H : NNReal, Q.map (fun z t => z (min t H)) =
      ((P {w | H < T w})⁻¹ • P.restrict {w | H < T w}).map (fun w t => Y (min t H) w))
    (k : Nat) (times : Fin k → NNReal)
    (A : Fin k → Set (WithTop NNReal × WithTop NNReal)) (hA : ∀ i, MeasurableSet (A i))
    (B : Set NNReal) (hB : MeasurableSet B) :
    P {w | T w ∈ B ∧ ∀ i, (if times i < T w then
      (((Y (times i) w).1 : WithTop NNReal),((Y (times i) w).2 : WithTop NNReal))
      else (⊤,⊤)) ∈ A i} =
    (Q.prod (P.map T)) {z | z.2 ∈ B ∧ ∀ i, (if times i < z.2 then
      (((z.1 (times i)).1 : WithTop NNReal),((z.1 (times i)).2 : WithTop NNReal))
      else (⊤,⊤)) ∈ A i} := by
  sorry
