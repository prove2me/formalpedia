-- Prove2me | Theorems.hex_53.hex_28.Thm_GrothendieckBessel_pairCoordinateFinset_snd_mem
-- name    : GrothendieckBessel.pairCoordinateFinset_snd_mem
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T08:38:24.084299+00:00
-- url     : https://prove2.me/theorems/5328806f-8de6-5109-b9fc-7b064ca7e54e
-- title:
--   Grothendieck Bessel: pair Coordinate Finset snd mem
-- statement:
--   The Grothendieck Bessel construction uses the pair Coordinate Finset snd mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/ProbabilityMoments.lean#L160-L164
-- source:
--   https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/ProbabilityMoments.lean#L160-L164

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

theorem GrothendieckBessel.pairCoordinateFinset_snd_mem
    {J : Type*} [DecidableEq J] {S : Finset (J × J)} {p : J × J}
    (hp : p ∈ S) :
    p.2 ∈ pairCoordinateFinset S := by sorry
