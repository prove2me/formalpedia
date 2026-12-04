-- Prove2me | Theorems.hex_8b.hex_e0.Thm_killedRegenerativeKernelConvolutionV1
-- name    : killedRegenerativeKernelConvolutionV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T14:17:48.804453+00:00
-- url     : https://prove2.me/theorems/8be08a7b-cbfc-5c09-b6cc-55f27379411a
-- title:
--   Killed regenerative increments give subprobability convolution kernels
-- statement:
--   The finite-valued distributions of a killed bivariate regenerative process have mass at most one and form a convolution semigroup whenever successive finite increments add back to the process.
-- source:
--   Kyprianou Chapter 7, Theorem 7.7, regenerative potential kernels

import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Group.Arithmetic
import Mathlib.Data.NNReal.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
open MeasureTheory Filter Set
open scoped NNReal ENNReal
set_option autoImplicit false

theorem killedRegenerativeKernelConvolutionV1
    {Omega : Type} [m : MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (G : NNReal → MeasurableSpace Omega)
    (Z : NNReal → Omega → NNReal × NNReal) (R : NNReal → Set Omega)
    (hG : ∀ r, G r ≤ m)
    (hZ : ∀ r, @Measurable Omega (NNReal × NNReal) (G r) inferInstance (Z r))
    (hR : ∀ r, MeasurableSet[G r] (R r))
    (hAdd : ∀ s t, ∀ᵐ w ∂P, w ∈ R (s+t) →
      Z s w + (Z (s+t) w - Z s w) = Z (s+t) w)
    (hReg : ∀ s t, ∀ D : Set Omega, MeasurableSet[G s] D →
      ∀ B : Set (NNReal × NNReal), MeasurableSet B →
      P (D ∩ R (s+t) ∩ {w | Z (s+t) w-Z s w ∈ B}) =
        P (D ∩ R s) * P (R t ∩ Z t ⁻¹' B)) :
    let K (r : NNReal) := Measure.map (Z r) (P.restrict (R r))
    (∀ r, K r univ ≤ 1) ∧
    ∀ s t, K (s+t) =
      Measure.map (fun p : (NNReal × NNReal) × (NNReal × NNReal) => p.1 + p.2)
        ((K s).prod (K t)) := by sorry
