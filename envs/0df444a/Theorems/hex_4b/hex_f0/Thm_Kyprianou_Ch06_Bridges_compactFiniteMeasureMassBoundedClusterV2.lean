-- Prove2me | Theorems.hex_4b.hex_f0.Thm_Kyprianou_Ch06_Bridges_compactFiniteMeasureMassBoundedClusterV2
-- name    : Kyprianou.Ch06.Bridges.compactFiniteMeasureMassBoundedClusterV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T20:23:53.702167+00:00
-- url     : https://prove2.me/theorems/4bf0773a-5f23-48cf-9a52-c8734f86e914
-- title:
--   Uniformly mass-bounded finite measures on a compact space have a weak cluster point
-- statement:
--   On the compact radial-angular square, the finite measures of uniformly bounded mass belong to a weakly compact family by Prokhorov compactness. Apply the cluster-point property to the sequence filter. Using a cluster point avoids a sequential metrisability assumption.
-- source:
--   Kyprianou (2006), Corollary 6.19

import Mathlib.MeasureTheory.Measure.Prokhorov
open MeasureTheory Set Filter Topology
open scoped NNReal
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.compactFiniteMeasureMassBoundedClusterV2 {A : Type} [TopologicalSpace A] [T2Space A]
    [MeasurableSpace A] [BorelSpace A] [CompactSpace A]
    (mu : Nat → FiniteMeasure A) (C : NNReal)
    (hm : ∀ n, (mu n).mass ≤ C) :
    ∃ nu : FiniteMeasure A, nu.mass ≤ C ∧ MapClusterPt nu atTop mu := by
  sorry
