-- Prove2me | Theorems.hex_76.hex_43.Thm_Kyprianou_Ch05_nonnegativeLaplaceZeroAtomOfVanishingV1
-- name    : Kyprianou.Ch05.nonnegativeLaplaceZeroAtomOfVanishingV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T00:48:50.145677+00:00
-- url     : https://prove2.me/theorems/764359ac-4ac7-4e6a-9f70-b40ee3496bb0
-- title:
--   nonnegativeLaplaceZeroAtomOfVanishingV1
-- statement:
--   The dominated-convergence Laplace limit equals the mass at zero. A geometric upper bound tends to zero, so the atom vanishes.
-- source:
--   Kyprianou (2006), Exercise 5.5(iv), positive drift

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
open MeasureTheory Set Filter ProbabilityTheory
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch05 Classical

theorem Kyprianou.Ch05.nonnegativeLaplaceZeroAtomOfVanishingV1
    {Omega : Type} [MeasurableSpace Omega] (P : Measure Omega)
    [IsProbabilityMeasure P] (D : Omega → ℝ) (hD : AEMeasurable D P)
    (hNonneg : ∀ᵐ w ∂P, 0 ≤ D w) (c : ℝ) (hc : 0 ≤ c) (hc1 : c < 1)
    (hL : ∀ n : ℕ, (∫ w, Real.exp (-(n : ℝ)*D w) ∂P) ≤ c^n) :
    P {w | D w = 0} = 0 := by sorry
