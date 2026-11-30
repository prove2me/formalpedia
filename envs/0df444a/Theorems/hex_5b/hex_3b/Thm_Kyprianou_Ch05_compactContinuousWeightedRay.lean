-- Prove2me | Theorems.hex_5b.hex_3b.Thm_Kyprianou_Ch05_compactContinuousWeightedRay
-- name    : Kyprianou.Ch05.compactContinuousWeightedRay
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T15:53:52.588723+00:00
-- url     : https://prove2.me/theorems/5b3b9473-15aa-4199-a64c-d9de2988e328
-- title:
--   Continuous-test convergence implies weighted upper-ray convergence at a null boundary
-- statement:
--   Continuous-test convergence implies weighted upper-ray convergence at a null boundary
-- source:
--   Kyprianou (2006), Chapter 5, Theorem 5.13 and Lemma 5.17.

import Mathlib
import Definitions.hex_41.hex_9e.Def_Kyprianou_Ch05_RegularVariation
open MeasureTheory Filter Set
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch05

theorem Kyprianou.Ch05.compactContinuousWeightedRay
    {I : Type} (l : Filter I) (N : I → Measure Real) (R : Measure Real)
    (hfin : ∀ i, N i univ ≠ ⊤) (hfinR : R univ ≠ ⊤)
    (hs : ∀ i, ∀ᵐ z ∂(N i), z ∈ Icc (0 : Real) 1)
    (hsR : ∀ᵐ z ∂ R, z ∈ Icc (0 : Real) 1)
    (hconv : ∀ f : Real → Real, Continuous f → Tendsto
      (fun i => ∫ z, f z ∂(N i)) l (nhds (∫ z, f z ∂ R)))
    (c : Real) (hc : 0 < c) (hAtom : R {c} = 0) :
    Tendsto (fun i => ((N i).withDensity
      (fun z : Real => ENNReal.ofReal ((max z c)⁻¹)) (Ici c)).toReal) l
      (nhds (((R.withDensity
        (fun z : Real => ENNReal.ofReal ((max z c)⁻¹))) (Ici c)).toReal)) := by sorry
