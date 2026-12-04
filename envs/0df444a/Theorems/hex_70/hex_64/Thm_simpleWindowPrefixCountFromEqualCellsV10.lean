-- Prove2me | Theorems.hex_70.hex_64.Thm_simpleWindowPrefixCountFromEqualCellsV10
-- name    : simpleWindowPrefixCountFromEqualCellsV10
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T11:20:59.576041+00:00
-- url     : https://prove2.me/theorems/70646679-f3a8-5019-a336-a2ef6e8fdd45
-- title:
--   Exact finite excursion prefix counts from equal cells
-- statement:
--   For a point configuration with distinct labels and finitely many points in a bounded marked window, counting occupied equal cells whose left boundary is strictly less than a fixed prefix time eventually gives the exact count on the right-closed prefix. This includes a point at the prefix boundary.
-- source:
--   Kyprianou Chapter 6 Theorem 6.15

import Theorems.hex_b6.hex_bb.Thm_finiteGridPrefixSelectionEventuallyExactV9
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Topology.MetricSpace.Basic
import Theorems.hex_0f.hex_98.Thm_simplePointSetEventuallySeparatedByMeshV9
open Set
open scoped NNReal
set_option autoImplicit false
open MeasureTheory Set
open scoped NNReal ENNReal
open MeasureTheory Set Filter
open scoped ENNReal
open MeasureTheory Set Filter Topology

theorem simpleWindowPrefixCountFromEqualCellsV10
    {E : Type} [MeasurableSpace E]
    (A : Set (NNReal × E)) (hDistinct : Set.InjOn Prod.fst A)
    (B : Set E) (hB : MeasurableSet B) (H : NNReal)
    (hFin : (A ∩ (Ioc 0 H ×ˢ B)).Finite) (t : NNReal) (ht : t ≤ H) :
    let μ := Measure.sum (fun a : A => Measure.dirac a.val)
    let d (n : Nat) := H/((n:NNReal)+1)
    let cell (n : Nat) (i : Fin (n+1)) :=
      Ioc ((i.val:NNReal)*d n) (((i.val+1:Nat):NNReal)*d n)
    ∀ᶠ n in atTop, (∑ i : Fin (n+1),
      if (i.val:NNReal)*d n < t ∧ μ (cell n i ×ˢ B) ≠ 0 then (1 : ENNReal) else 0) =
        μ (Ioc 0 t ×ˢ B) := by sorry
