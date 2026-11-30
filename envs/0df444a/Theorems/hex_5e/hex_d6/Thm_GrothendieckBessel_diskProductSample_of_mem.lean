-- Prove2me | Theorems.hex_5e.hex_d6.Thm_GrothendieckBessel_diskProductSample_of_mem
-- name    : GrothendieckBessel.diskProductSample_of_mem
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T08:43:47.563811+00:00
-- url     : https://prove2.me/theorems/5ed6c924-ad0e-5a26-a0c2-823db679682e
-- title:
--   Grothendieck Bessel: disk Product Sample of mem
-- statement:
--   The Grothendieck Bessel construction uses the disk Product Sample of mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/ProbabilityMoments.lean#L197-L206
-- source:
--   https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/ProbabilityMoments.lean#L197-L206

import Definitions.hex_35.hex_60.Def_Lean_Code_FiniteBlackBox
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.FiniteMeasurePi
import Mathlib.MeasureTheory.Measure.Prokhorov
import Definitions.hex_65.hex_af.Def_Lean_Code_ProbabilityMoments
set_option autoImplicit true
noncomputable section
open MeasureTheory Set Filter Topology
open scoped BigOperators ComplexConjugate ENNReal BoundedContinuousFunction
open GrothendieckBessel

theorem GrothendieckBessel.diskProductSample_of_mem
    {J : Type*} [DecidableEq J]
    {T : Finset J}
    {a : {j // j ∈ T} → ℝ → ℂ}
    {ha_bound : ∀ j t, t ∈ unitInterval → ‖a j t‖ ≤ 1}
    {j : J} (hj : j ∈ T) {t : ℝ} (ht : t ∈ unitInterval) :
    ((diskProductSample T a ha_bound t j : ClosedComplexUnitDisk) : ℂ) =
      a ⟨j, hj⟩ t := by sorry
