-- Prove2me | Theorems.hex_a5.hex_81.Thm_Kyprianou_Ch10_LampertiRepair_spliced_live_cadlag_and_restoration
-- name    : Kyprianou.Ch10.LampertiRepair.spliced_live_cadlag_and_restoration
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T17:48:35.724524+00:00
-- url     : https://prove2.me/theorems/a5813c60-68f3-552d-8602-2d771f7acbef
-- title:
--   The live splice has the required one-sided path limits
-- statement:
--   Use one-sided limits on each part and concatenate at the actual finite seam with the supplied left and right limits.
-- source:
--   Kyprianou (2006), Chapter 10.

import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Instances.ENNReal.Lemmas
open Set Filter
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.spliced_live_cadlag_and_restoration (f g lf lg : ℝ≥0 → ℝ) (W : ℝ≥0 → ℝ)
    (L C : ℝ≥0∞) (Z : Bool)
    (hCL : Z = false → C = L)
    (hF : ∀ t : ℝ≥0, (t : ℝ≥0∞) < L → ContinuousWithinAt f (Ici t) t)
    (hFL : ∀ t : ℝ≥0, 0 < t → (t : ℝ≥0∞) < L →
      Tendsto f (𝓝[<] t) (𝓝 (lf t)) ∧ lf t ≤ f t)
    (hFall : Z = true → L ≠ ⊤ → Tendsto f (𝓝[<] L.toNNReal) (𝓝 0))
    (hG : ∀ t, ContinuousWithinAt g (Ici t) t)
    (hGL : ∀ t, 0 < t → Tendsto g (𝓝[<] t) (𝓝 (lg t)) ∧ lg t ≤ g t)
    (h0 : g 0 = 0)
    (hW : ∀ t : ℝ≥0, (t : ℝ≥0∞) < C →
      W t = if Z = true ∧ L ≤ (t : ℝ≥0∞) then g (t-L.toNNReal) else f t) :
    (∀ t : ℝ≥0, (t : ℝ≥0∞) < C → ContinuousWithinAt W (Ici t) t) ∧
    ∃ ℓ : ℝ≥0 → ℝ, ∀ t : ℝ≥0, 0 < t → (t : ℝ≥0∞) < C →
      Tendsto W (𝓝[<] t) (𝓝 (ℓ t)) ∧ ℓ t ≤ W t := by
  sorry
