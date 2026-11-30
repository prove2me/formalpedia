-- Prove2me | Theorems.hex_91.hex_9d.Thm_Kyprianou_Ch05_compactMomentContinuousTest
-- name    : Kyprianou.Ch05.compactMomentContinuousTest
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T15:54:31.038803+00:00
-- url     : https://prove2.me/theorems/919d77ab-2af8-46b6-b235-74d2f62b19e3
-- title:
--   Compact moments imply convergence of continuous test integrals
-- statement:
--   Compact moments imply convergence of continuous test integrals
-- source:
--   Kyprianou (2006), Chapter 5, Theorem 5.13 and Lemma 5.17.

import Mathlib
import Definitions.hex_41.hex_9e.Def_Kyprianou_Ch05_RegularVariation
open MeasureTheory Filter Set
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch05

theorem Kyprianou.Ch05.compactMomentContinuousTest
    {I : Type} (l : Filter I) (N : I → Measure Real) (R : Measure Real)
    (hfin : ∀ i, N i univ ≠ ⊤) (hfinR : R univ ≠ ⊤)
    (hs : ∀ i, ∀ᵐ z ∂(N i), z ∈ Icc (0 : Real) 1)
    (hsR : ∀ᵐ z ∂ R, z ∈ Icc (0 : Real) 1)
    (hi : ∀ (i : I) (n : Nat), Integrable (fun z : Real => z^n) (N i))
    (hiR : ∀ n : Nat, Integrable (fun z : Real => z^n) R)
    (hmom : ∀ n : Nat, Tendsto (fun i => ∫ z : Real, z^n ∂(N i)) l
      (nhds (∫ z : Real, z^n ∂ R))) :
    ∀ f : Real → Real, Continuous f → Tendsto
      (fun i => ∫ z, f z ∂(N i)) l (nhds (∫ z, f z ∂ R)) := by sorry
