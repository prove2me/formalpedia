-- Prove2me | Theorems.hex_b9.hex_41.Thm_HsVirial_hardSphereActive_mk
-- name    : HsVirial.hardSphereActive_mk
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:21:27.038214+00:00
-- url     : https://prove2.me/theorems/b94143a4-fade-5c68-b879-84e8ae6cdca4
-- title:
--   Hs Virial: hard Sphere Active mk
-- statement:
--   The Hs Virial construction uses the hard Sphere Active mk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/MayerNBC.lean#L707-L710
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/MayerNBC.lean#L707-L710

import Definitions.hex_05.hex_6e.Def_GraphicMatroid
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.Analysis.Normed.Ring.Int
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Definitions.hex_e8.hex_d4.Def_MayerNBC
set_option autoImplicit true
open HsVirial
open Set
open SimpleGraph
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] [LinearOrder (Sym2 V)]

theorem HsVirial.hardSphereActive_mk {k d : Nat}
    (r : AnchoredHSConfiguration k d) (i j : Fin (k + 1)) :
    hardSphereActive r s(i, j) = decide (‖r.1 i - r.1 j‖ < (1 : ℝ)) := by sorry

attribute [defeq] HsVirial.hardSphereActive_mk
