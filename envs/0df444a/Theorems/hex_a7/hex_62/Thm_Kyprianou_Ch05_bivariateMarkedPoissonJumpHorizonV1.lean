-- Prove2me | Theorems.hex_a7.hex_62.Thm_Kyprianou_Ch05_bivariateMarkedPoissonJumpHorizonV1
-- name    : Kyprianou.Ch05.bivariateMarkedPoissonJumpHorizonV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T09:56:46.034189+00:00
-- url     : https://prove2.me/theorems/a762fa11-a405-58b2-a316-54a9b79b544d
-- title:
--   bivariateMarkedPoissonJumpHorizonV1
-- statement:
--   The finite-horizon discounted marked jump integrals converge to the expected measurable bivariate passage functional. Use measurable Poisson integrals, monotone horizon exhaustion and the pathwise unique marked crossing reindexing.
-- source:
--   Kyprianou (2006), Chapter 5, Exercise 5.4.

import Theorems.hex_15.hex_a5.Thm_Kyprianou_Ch05_pointFamilyPairLIntegralV1
import Theorems.hex_29.hex_44.Thm_Kyprianou_Ch05_pointFamilyJointRestrictedIntegralMeasurableV1
import Theorems.hex_26.hex_25.Thm_Kyprianou_Ch05_nonnegativeKernelHorizonExhaustionV1
import Definitions.hex_92.hex_28.Def_KLSModular_LevyStochCalc_Poisson_RandomMeasure
import Definitions.hex_81.hex_35.Def_LeanLevy_RandomMeasure_PoissonFiltration
open MeasureTheory ProbabilityTheory Filter Set Complex Topology Kyprianou.Ch05
open scoped NNReal ENNReal Classical
set_option autoImplicit false

theorem Kyprianou.Ch05.bivariateMarkedPoissonJumpHorizonV1
    {Λ : Type} [MeasurableSpace Λ] (Q : Measure Λ) [IsProbabilityMeasure Q]
    (Pi : Measure (ℝ × ℝ)) [SigmaFinite Pi]
    (K : ℕ → Λ → ℕ) (Z : ℕ → ℕ → Λ → ℝ × (ℝ × ℝ))
    (hd : IsPoissonPointFamily K Z ((volume : Measure ℝ).prod Pi) Q)
    (N : LevyStochCalc.Poisson.PoissonRandomMeasure.{0,0,0} Q Pi)
    (hN : ∀ w, N.N w = (poissonRandomMeasure K Z w).restrict (Ici (0 : ℝ) ×ˢ univ))
    (X Y V W : NNReal → Λ → ℝ)
    (hX : ∀ t, Measurable (X t)) (hY : ∀ t, Measurable (Y t))
    (hV : Measurable (Function.uncurry V)) (hW : Measurable (Function.uncurry W))
    (hL : ∀ᵐ w ∂Q, ∀ t, 0 < t →
      V t w = Function.leftLim (fun s => X s w) t ∧ W t w = Function.leftLim (fun s => Y s w) t)
    (hreg : ∀ᵐ w ∂Q, Monotone (fun t => X t w) ∧ Monotone (fun t => Y t w) ∧
      Y 0 w = 0 ∧ (∀ t, ContinuousWithinAt (fun s => X s w) (Ici t) t) ∧
      (∀ t, ContinuousWithinAt (fun s => Y s w) (Ici t) t))
    (hinj : ∀ᵐ w ∂Q, ∀ i j : ℕ × ℕ, i.2 < K i.1 w → j.2 < K j.1 w →
      (Z i.1 i.2 w).1 = (Z j.1 j.2 w).1 → i = j)
    (hmark : ∀ᵐ w ∂Q,
      (∀ i : ℕ × ℕ, i.2 < K i.1 w → 0 < (Z i.1 i.2 w).1 →
        let t := (Z i.1 i.2 w).1.toNNReal
        X t w - Function.leftLim (fun s => X s w) t = (Z i.1 i.2 w).2.1 ∧
        Y t w - Function.leftLim (fun s => Y s w) t = (Z i.1 i.2 w).2.2) ∧
      (∀ t : NNReal, 0 < t → 0 < Y t w - Function.leftLim (fun s => Y s w) t →
        ∃ i : ℕ × ℕ, i.2 < K i.1 w ∧ (Z i.1 i.2 w).1 = (t : ℝ)))
    (η x : ℝ) (T S B A : Set ℝ)
    (hT : MeasurableSet T) (hS : MeasurableSet S) (hB : MeasurableSet B) (hA : MeasurableSet A)
    (hBp : B ⊆ Icc (0 : ℝ) x)
    (H : (NNReal → ℝ × ℝ) → ENNReal) (hHmeas : Measurable H)
    (hH : ∀ f g : NNReal → ℝ, Monotone f → Monotone g → g 0 = 0 →
      (∀ t, ContinuousWithinAt f (Ici t) t) → (∀ t, ContinuousWithinAt g (Ici t) t) →
      H (fun t => (f t,g t)) = ∑' t : NNReal,
        if 0 < t ∧ g t > x ∧ Function.leftLim g t ∈ Icc (0 : ℝ) x ∧
          g t-x ∈ A ∧ x-Function.leftLim g t ∈ B ∧
          f t-Function.leftLim f t ∈ T ∧ Function.leftLim f t ∈ S
        then ENNReal.ofReal (Real.exp (-η*(t : ℝ))) else 0) :
    let psi := fun (s : ℝ) (z : ℝ × ℝ) (w : Λ) =>
      if 0 < s ∧ z.1 ∈ T ∧ V s.toNNReal w ∈ S ∧
        x-W s.toNNReal w ∈ B ∧ W s.toNNReal w+z.2-x ∈ A ∧
        W s.toNNReal w ≤ x ∧ x < W s.toNNReal w+z.2
      then ENNReal.ofReal (Real.exp (-η*s)) else 0
    Tendsto (fun n : ℕ => ∫⁻ w, ∫⁻ z in Icc (0 : ℝ) (n : ℝ) ×ˢ univ,
      psi z.1 z.2 w ∂(N.N w) ∂Q) atTop (nhds (∫⁻ f, H f ∂(Q.map (fun w t => (X t w,Y t w))))) := by sorry
