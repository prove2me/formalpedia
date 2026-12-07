-- Prove2me | Theorems.hex_ab.hex_68.Thm_Kyprianou_Ch10_LampertiRepair_restored_external_seam_cadlag
-- name    : Kyprianou.Ch10.LampertiRepair.restored_external_seam_cadlag
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T16:51:22.310926+00:00
-- url     : https://prove2.me/theorems/ab68a996-3519-516d-bdaa-da0fbd592684
-- title:
--   The restored external seam preserves right continuity and left limits
-- statement:
--   Join a fresh càdlàg continuation to the prescribed finite left seam.
-- source:
--   Kyprianou (2006), Chapter 10.

import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Instances.ENNReal.Lemmas
open Set Filter
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.restored_external_seam_cadlag (W lf g lg : ℝ≥0 → ℝ) (C : ℝ≥0∞) (v : ℝ)
    (hWR : ∀ t : ℝ≥0, (t : ℝ≥0∞) < C → ContinuousWithinAt W (Ici t) t)
    (hWL : ∀ t : ℝ≥0, 0 < t → (t : ℝ≥0∞) < C →
      Tendsto W (𝓝[<] t) (𝓝 (lf t)) ∧ lf t ≤ W t)
    (hLeft : C ≠ ⊤ → Tendsto W (𝓝[<] C.toNNReal) (𝓝 v))
    (hG : ∀ t, ContinuousWithinAt g (Ici t) t)
    (hGL : ∀ t, 0 < t → Tendsto g (𝓝[<] t) (𝓝 (lg t)) ∧ lg t ≤ g t)
    (h0 : g 0 = 0) :
    let V (t : ℝ≥0) := if (t : ℝ≥0∞) < C then W t else v + g (t-C.toNNReal)
    (∀ t, ContinuousWithinAt V (Ici t) t) ∧
    ∃ ℓ : ℝ≥0 → ℝ, ∀ t : ℝ≥0, 0 < t → Tendsto V (𝓝[<] t) (𝓝 (ℓ t)) ∧ ℓ t ≤ V t := by
  sorry
