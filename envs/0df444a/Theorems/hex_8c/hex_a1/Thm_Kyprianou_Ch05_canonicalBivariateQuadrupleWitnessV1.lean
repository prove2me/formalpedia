-- Prove2me | Theorems.hex_8c.hex_a1.Thm_Kyprianou_Ch05_canonicalBivariateQuadrupleWitnessV1
-- name    : Kyprianou.Ch05.canonicalBivariateQuadrupleWitnessV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T16:35:59.954976+00:00
-- url     : https://prove2.me/theorems/8ca1273a-1e7f-4f1e-a111-22d76d394bb0
-- title:
--   Canonical vector Poisson crossing witness and occupation limits
-- statement:
--   On the canonical marked Poisson model with the prescribed joint Levy increments, construct the predictable discounted crossing indicator. Its finite-horizon jump-integral expectations tend to the original killed passage probability by joint path-law transfer; its intensity-integral expectations tend to the stated potential kernel by the occupation identity. This isolates canonical path construction and transfer from the separate generic compensation theorem.
-- source:
--   Kyprianou (2006), Chapter 5 Exercise 5.4, solution equation (S.8).

import Mathlib
import Definitions.hex_fb.hex_2b.Def_Kyprianou_Ch03_IsSubordinator
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Definitions.hex_de.hex_e2.Def_Kyprianou_Ch05_BivariateKilledSubordinator
import Definitions.hex_81.hex_35.Def_LeanLevy_RandomMeasure_PoissonFiltration
import Definitions.hex_92.hex_28.Def_KLSModular_LevyStochCalc_Poisson_RandomMeasure
open MeasureTheory Filter ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false
open Set Topology Kyprianou.Ch05
open scoped Classical

theorem Kyprianou.Ch05.canonicalBivariateQuadrupleWitnessV1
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
    (hLeftY : IsLeftLimitVersion P Y Yleft)
    [SigmaFinite Pi]
    {Lambda : Type} [MeasurableSpace Lambda]
    (Q : Measure Lambda) [IsProbabilityMeasure Q]
    (K : ℕ → Lambda → ℕ) (Z : ℕ → ℕ → Lambda → ℝ × (ℝ × ℝ))
    (hd : IsPoissonPointFamily K Z ((volume : Measure ℝ).prod Pi) Q)
    (N : LevyStochCalc.Poisson.PoissonRandomMeasure.{0,0,0} Q Pi)
    (hN : ∀ w, N.N w = (poissonRandomMeasure K Z w).restrict (Ici (0 : ℝ) ×ˢ univ))
    (F : Filtration NNReal inferInstance)
    (hF : ∀ t : NNReal, F t = prmEvalSigma K Z ((volume : Measure ℝ).prod Pi)
      (Iic (t : ℝ) ×ˢ univ))
    (x : Real) (hx : 0 < x) (T S B A : Set Real)
    (hT : MeasurableSet T) (hS : MeasurableSet S)
    (hB : MeasurableSet B) (hA : MeasurableSet A)
    (hTp : T ⊆ Ici (0 : Real)) (hSp : S ⊆ Ici (0 : Real))
    (hBp : B ⊆ Icc (0 : Real) x) (hAp : A ⊆ Ioi (0 : Real)) :
    ∃ psi : ℝ → (ℝ × ℝ) → Lambda → ENNReal,
      Measurable[F.predictable.prod inferInstance]
        (fun z : (NNReal × Lambda) × (ℝ × ℝ) => psi (z.1.1 : ℝ) z.2 z.1.2) ∧
      Tendsto (fun n : ℕ => ∫⁻ w, ∫⁻ z in Icc (0 : ℝ) (n : ℝ) ×ˢ univ,
        psi z.1 z.2 w ∂(N.N w) ∂Q) atTop (nhds (P {omega : Omega |
        PassageFinite Y death x omega ∧
        (X (passageFiniteTime Y death x omega) omega -
          Xleft (passageFiniteTime Y death x omega) omega) ∈ T ∧
        Xleft (passageFiniteTime Y death x omega) omega ∈ S ∧
        (x - Yleft (passageFiniteTime Y death x omega) omega) ∈ B ∧
        (Y (passageFiniteTime Y death x omega) omega-x) ∈ A})) ∧
      Tendsto (fun n : ℕ => ∫⁻ w, ∫⁻ t in Icc (0 : ℝ) (n : ℝ),
        ∫⁻ z, psi t z w ∂Pi ∂volume ∂Q) atTop (nhds (bivariateQuadrupleKernel U Pi x T S B A)) := by sorry
