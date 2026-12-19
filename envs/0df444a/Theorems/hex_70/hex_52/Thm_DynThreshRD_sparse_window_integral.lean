-- Prove2me | Theorems.hex_70.hex_52.Thm_DynThreshRD_sparse_window_integral
-- name    : DynThreshRD.sparse_window_integral
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T00:20:23.803808+00:00
-- url     : https://prove2.me/theorems/7052cbc3-8dd3-5419-a0b3-2859d79da465
-- title:
--   Exact rescaling of a visit-window integral in either group
-- statement:
--   At an active period t of width b, integrating a bounded measurable function supported on the standardized window against the group visit mark gives b times its Lebesgue integral weighted by the group density profile. The bottom mark contributes zero.
-- source:
--   Ghosh–Wager, https://arxiv.org/pdf/2512.15244v2, Lemma C.1 kernel rescaling and (C.1), applied to the one-visit example.

import Definitions.hex_e8.hex_a9.Def_DynThreshRD_SparseStatistics
open scoped ENNReal Topology
open MeasureTheory ProbabilityTheory Filter Set Matrix
open scoped ENNReal Topology

namespace DynThreshRD
open SparseDesign in
theorem sparse_window_integral (t : ℕ) (ha : active t) (b : Bool) (F : ℝ → ℝ) (mF : Measurable F)
    (hB : ∃ C, ∀ u, |F u| ≤ C) (hs : ∀ u, 1 < |u| → F u = 0) :
    (∫ x, (if x = (⊥ : EReal) then 0 else F (x.toReal / width t)) ∂scheduled (groupLabel t b)) =
      width t * ∫ u, profile b u * F u := by sorry
end DynThreshRD
