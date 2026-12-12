-- Prove2me | Theorems.hex_5c.hex_86.Thm_AdaptiveRefresh_Main_RAMImplementation_packed_sampled_degree
-- name    : AdaptiveRefresh.Main.RAMImplementation.packed_sampled_degree
-- status  : Proved
-- author  : @diandian
-- created : 2026-12-11T22:46:48.822459+00:00
-- url     : https://prove2.me/theorems/5c864a94-f870-57df-bc29-71d69538f377
-- title:
--   Packed sampled degree from the incident-edge count
-- statement:
--   If all sampled edges have a common weight, the degree of a vertex in the packed output equals its incident-list length times that weight.

import Definitions.hex_0f.hex_e9.Def_AdaptiveRefresh_Main_RAMRepairLayout
open MeasureTheory Filter Set VehicleRoutingSurvey.Routing
open scoped Classical BigOperators ENNReal Topology

theorem AdaptiveRefresh.Main.RAMImplementation.packed_sampled_degree : ∀ (b : AdaptiveRefresh.Main.RAMImplementation.SampledBases) (G : AdaptiveRefresh.Main.Graph) (H : List ℕ)
  (halves : ℕ → List ℕ) (w : ℕ → ℝ) (s : VehicleRoutingSurvey.Routing.ArithmeticState) (u : Fin b.n) (weight : ℝ),
  AdaptiveRefresh.Main.RAMImplementation.SampledGraphInv b G H halves w s.nm s.rm →
    (∀ i ∈ H, w i = weight) →
      AdaptiveRefresh.Main.degree b.n (AdaptiveRefresh.Main.readOutput s) u = ↑(s.nm (b.degHBase + ↑u)) * weight := by sorry
