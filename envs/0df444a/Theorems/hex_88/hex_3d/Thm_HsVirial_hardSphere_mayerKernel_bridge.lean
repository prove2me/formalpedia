-- Prove2me | Theorems.hex_88.hex_3d.Thm_HsVirial_hardSphere_mayerKernel_bridge
-- name    : HsVirial.hardSphere_mayerKernel_bridge
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:38:06.852121+00:00
-- url     : https://prove2.me/theorems/883dd881-ac67-5997-b515-5c3055a1a667
-- title:
--   Hs Virial: hard Sphere mayer Kernel bridge
-- statement:
--   The Hs Virial construction uses the hard Sphere mayer Kernel bridge property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/MayerNBC.lean#L712-L717
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/MayerNBC.lean#L712-L717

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

theorem HsVirial.hardSphere_mayerKernel_bridge {k d : Nat}
    [LinearOrder (Sym2 (Fin (k + 1)))]
    (r : AnchoredHSConfiguration k d) :
    mayerKernel (hardSphereActive r) =
      m (overlapGraph (hardSphereActive r)) := by sorry
