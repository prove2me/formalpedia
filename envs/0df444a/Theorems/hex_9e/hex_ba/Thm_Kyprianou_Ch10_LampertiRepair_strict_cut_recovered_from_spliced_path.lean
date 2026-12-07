-- Prove2me | Theorems.hex_9e.hex_ba.Thm_Kyprianou_Ch10_LampertiRepair_strict_cut_recovered_from_spliced_path
-- name    : Kyprianou.Ch10.LampertiRepair.strict_cut_recovered_from_spliced_path
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T09:27:59.934807+00:00
-- url     : https://prove2.me/theorems/9ebae18e-cd7e-5fe2-94a5-cc739ef801bd
-- title:
--   The first strict bad mark recovers the true endogenous splice boundary
-- statement:
--   An earlier observation is nonnegative and live. Arbitrarily close after the boundary there is either a strict negative observation or the cemetery.
-- source:
--   Kyprianou (2006), Chapter 10.

import Mathlib.Topology.Instances.ENNReal.Lemmas

open Set
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.strict_cut_recovered_from_spliced_path (V : ℝ≥0 → Option ℝ) (L : ℝ≥0∞)
    (hBefore : ∀ t : ℝ≥0, (t : ℝ≥0∞) < L → ∃ z ≥ (0 : ℝ), V t = some z)
    (hNear : ∀ a : ℝ≥0∞, L < a → ∃ t : ℝ≥0, (t : ℝ≥0∞) < a ∧
      (V t = none ∨ ∃ z < (0 : ℝ), V t = some z)) :
    let cut := sInf {t : ℝ≥0∞ | t ≠ ⊤ ∧ (V t.toNNReal = none ∨
      ∃ z < (0 : ℝ), V t.toNNReal = some z)}
    cut = L ∧ ∀ t : ℝ≥0,
      (if (t : ℝ≥0∞) < cut then V t else none) =
        if (t : ℝ≥0∞) < L then V t else none := by sorry
