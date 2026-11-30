-- Prove2me | Theorems.hex_b8.hex_3b.Thm_Kyprianou_Ch05_subordinatorZeroAtomLowerBoundOfLaplaceBoundV1
-- name    : Kyprianou.Ch05.subordinatorZeroAtomLowerBoundOfLaplaceBoundV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T00:15:30.360563+00:00
-- url     : https://prove2.me/theorems/b83b37b9-501d-4ee0-95ca-c0531fcdcc7d
-- title:
--   Lower bound on the zero atom from uniformly bounded Laplace transforms
-- statement:
--   Replace the nonnegative random variable by its measurable version. The existing dominated-convergence Laplace limit gives the mass of its zero atom. Pass the uniform lower bound to that limit and transfer the atom back by almost-everywhere equality.
-- source:
--   Kyprianou (2006), Exercise 5.5(iv), finite activity

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
open MeasureTheory Set Filter ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch05 Classical

theorem Kyprianou.Ch05.subordinatorZeroAtomLowerBoundOfLaplaceBoundV1
    {Omega : Type} [MeasurableSpace Omega] (P : Measure Omega)
    [IsProbabilityMeasure P] (D : Omega → ℝ) (hD : AEMeasurable D P)
    (hNonneg : ∀ᵐ w ∂P, 0 ≤ D w) (c : ℝ)
    (hL : ∀ n : ℕ, c ≤ ∫ w, Real.exp (-(n : ℝ)*D w) ∂P) :
    c ≤ (P {w | D w = 0}).toReal := by sorry
