-- Prove2me | Theorems.hex_d2.hex_41.Thm_HsVirial_hardSphere_factorial_measure_bridge
-- name    : HsVirial.hardSphere_factorial_measure_bridge
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:38:11.570301+00:00
-- url     : https://prove2.me/theorems/d241d0cd-7d7a-5ebd-8a62-b0021cd27745
-- title:
--   Hs Virial: hard Sphere factorial measure bridge
-- statement:
--   The Hs Virial construction uses the hard Sphere factorial measure bridge property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/MayerNBC.lean#L719-L733
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/MayerNBC.lean#L719-L733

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

theorem HsVirial.hardSphere_factorial_measure_bridge {k d : Nat}
    [LinearOrder (Sym2 (Fin (k + 1)))]
    [MeasurableSpace (AnchoredHSConfiguration k d)]
    (μ : Measure (AnchoredHSConfiguration k d))
    (hmeas : ∀ T ∈ treeUniverse (V := Fin (k + 1)),
      MeasurableSet (nbcRegion (V := Fin (k + 1))
        (hardSphereActive (k := k) (d := d)) T)) :
    ((Fintype.card (Fin (k + 1))).factorial : ℝ≥0∞) *
        absClusterCoefficient μ (hardSphereActive (k := k) (d := d)) =
      ∑ T ∈ treeUniverse (V := Fin (k + 1)),
      μ (nbcRegion (V := Fin (k + 1))
        (hardSphereActive (k := k) (d := d)) T) := by sorry
