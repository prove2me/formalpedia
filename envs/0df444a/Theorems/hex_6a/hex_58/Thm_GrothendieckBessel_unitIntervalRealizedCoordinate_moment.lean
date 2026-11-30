-- Prove2me | Theorems.hex_6a.hex_58.Thm_GrothendieckBessel_unitIntervalRealizedCoordinate_moment
-- name    : GrothendieckBessel.unitIntervalRealizedCoordinate_moment
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T08:47:09.478128+00:00
-- url     : https://prove2.me/theorems/6a58f3e8-34bd-5887-9bf0-514c6f2837fd
-- title:
--   Grothendieck Bessel: unit Interval Realized Coordinate moment
-- statement:
--   The Grothendieck Bessel construction uses the unit Interval Realized Coordinate moment property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/UnitIntervalRealization.lean#L62-L98
-- source:
--   https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/UnitIntervalRealization.lean#L62-L98

import Definitions.hex_65.hex_af.Def_Lean_Code_ProbabilityMoments
import Mathlib.Probability.Kernel.Representation
import Definitions.hex_d4.hex_a2.Def_Lean_Code_UnitIntervalRealization
set_option autoImplicit true
noncomputable section
open MeasureTheory
open scoped BigOperators ComplexConjugate ENNReal unitInterval
open GrothendieckBessel

theorem GrothendieckBessel.unitIntervalRealizedCoordinate_moment
    {J : Type*} [Countable J]
    {ν : ProbabilityMeasure (ClosedComplexUnitDiskProduct J)}
    {g : I → ClosedComplexUnitDiskProduct J}
    (hg_meas : Measurable g)
    (hg_map : Measure.map g volume =
      (ν : Measure (ClosedComplexUnitDiskProduct J)))
    (j k : J) :
    l2InnerOn unitInterval (unitIntervalRealizedCoordinate g j)
        (unitIntervalRealizedCoordinate g k) =
      ∫ x, diskMomentBCF j k x
        ∂(ν : Measure (ClosedComplexUnitDiskProduct J)) := by sorry
