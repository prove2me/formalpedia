-- Prove2me | Theorems.hex_76.hex_01.Thm_Kyprianou_Ch05_exercise54CorrelatedBivariateQuadrupleLawV2
-- name    : Kyprianou.Ch05.exercise54CorrelatedBivariateQuadrupleLawV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T13:14:35.744894+00:00
-- url     : https://prove2.me/theorems/7601e618-9d37-5fcd-96e4-2ca9124de939
-- title:
--   Exercise 5.4: bivariate quadruple law with joint Levy increments explicit
-- statement:
--   Let the bivariate subordinator have stationary independent joint increments and a joint Levy measure with no mass at the zero vector, in addition to the marginal path and independent killing assumptions. Establish the full quadruple law at the strict crossing of the second coordinate. Dependence between coordinates is allowed. The joint increment hypotheses make the vector compensation setting explicit.
-- source:
--   Kyprianou (2006), Exercise 5.4, pp. 134–135, 324; crossing-coordinate correction and explicit bivariate Levy hypotheses

import Mathlib
import Definitions.hex_fb.hex_2b.Def_Kyprianou_Ch03_IsSubordinator
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Definitions.hex_de.hex_e2.Def_Kyprianou_Ch05_BivariateKilledSubordinator
open MeasureTheory Filter ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false

namespace Kyprianou.Ch05

/-- Exercise 5.4: full quadruple joint law, with possibly correlated
bivariate subordinators. The second process Y crosses level x, as the
printed U(ds,x-dy) Pi(dt,du+y) kernel requires; the source's tau_X
label is inconsistent with its own formula and is flagged for review. -/
theorem exercise54CorrelatedBivariateQuadrupleLawV2
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X Y Xleft Yleft : NNReal → Omega → Real)
    (death : Omega → WithTop NNReal)
    (eta dX dY : Real)
    (Pi U : Measure (Real × Real))
    (hBivariate : IsKilledBivariateSubordinator P X Y death eta dX dY Pi)
    (hJointStationary : ∀ s t : NNReal,
      P.map (fun omega : Omega =>
        (X (s+t) omega - X s omega, Y (s+t) omega - Y s omega)) =
      P.map (fun omega : Omega => (X t omega, Y t omega)))
    (hJointIndependent : ∀ (n : Nat) (times : Fin (n+1) → NNReal),
      Monotone times →
      iIndepFun (fun i : Fin n => fun omega : Omega =>
        (X (times i.succ) omega - X (times i.castSucc) omega,
         Y (times i.succ) omega - Y (times i.castSucc) omega)) P)
    (hNoZeroMark : Pi {((0 : Real), (0 : Real))} = 0)
    (hPotential : IsBivariateKilledPotential P X Y death U)
    (hLeftX : IsLeftLimitVersion P X Xleft)
    (hLeftY : IsLeftLimitVersion P Y Yleft) :
  ∀ x : Real, 0 < x →
    ∀ T S B A : Set Real,
      MeasurableSet T → MeasurableSet S →
      MeasurableSet B → MeasurableSet A →
      T ⊆ Set.Ici (0 : Real) → S ⊆ Set.Ici (0 : Real) →
      B ⊆ Set.Icc (0 : Real) x → A ⊆ Set.Ioi (0 : Real) →
      P {omega : Omega |
        PassageFinite Y death x omega ∧
        (X (passageFiniteTime Y death x omega) omega -
          Xleft (passageFiniteTime Y death x omega) omega) ∈ T ∧
        Xleft (passageFiniteTime Y death x omega) omega ∈ S ∧
        (x - Yleft (passageFiniteTime Y death x omega) omega) ∈ B ∧
        (Y (passageFiniteTime Y death x omega) omega-x) ∈ A} =
       bivariateQuadrupleKernel U Pi x T S B A
 := by
  sorry

end Kyprianou.Ch05
