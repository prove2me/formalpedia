-- Prove2me | Theorems.hex_72.hex_2d.Thm_HsVirial_hardSphereScalarShear_apply_of_ne
-- name    : HsVirial.hardSphereScalarShear_apply_of_ne
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:40:33.266948+00:00
-- url     : https://prove2.me/theorems/722d838d-0d38-486a-86ee-07768da33f4f
-- title:
--   Hs Virial: hard Sphere Scalar Shear apply of ne
-- statement:
--   The Hs Virial construction uses the hard Sphere Scalar Shear apply of ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereTree.lean#L250-L258
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereTree.lean#L250-L258

import Definitions.hex_4c.hex_4d.Def_HardSphereFork
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Definitions.hex_ad.hex_08.Def_HardSphereTree
set_option autoImplicit true
open HsVirial
open Set
open Metric
open SimpleGraph
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section

theorem HsVirial.hardSphereScalarShear_apply_of_ne
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (parent child q : ι) (hpc : parent ≠ child) (hqc : q ≠ child)
    (x : ι → ℝ) :
    hardSphereScalarShear parent child hpc x q = x q := by sorry
