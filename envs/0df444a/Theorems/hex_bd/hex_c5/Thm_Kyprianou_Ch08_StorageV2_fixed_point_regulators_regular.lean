-- Prove2me | Theorems.hex_bd.hex_c5.Thm_Kyprianou_Ch08_StorageV2_fixed_point_regulators_regular
-- name    : Kyprianou.Ch08.StorageV2.fixed_point_regulators_regular
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T12:30:21.145626+00:00
-- url     : https://prove2.me/theorems/bdc5e66d-f36e-54ad-8801-79e30fd9f4c1
-- title:
--   Two-sided Skorokhod fixed-point regulators are nondecreasing and right-continuous
-- statement:
--   Fixed-point upper and lower regulators are monotone and keep the controlled path in the capacity interval. For positive capacity and a right-continuous input both regulators are right-continuous.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Definitions.hex_8f.hex_ef.Def_Kyprianou_Ch08_StorageSkorokhodCore
import Mathlib.Tactic.Linarith

set_option autoImplicit false
open Set Filter Topology Function Kyprianou.Ch08.StorageV2.DeterministicConstruction

/-! Adapted from the deterministic right-continuity argument of the
accepted Avram positive-barrier proof, submission
240e94d6-648d-401d-ab3e-e97ea0c4d17d. -/

theorem Kyprianou.Ch08.StorageV2.fixed_point_regulators_regular (y : ℝ → ℝ) (a : ℝ) (F G : ℝ → ℝ) (h : FP y a F G)
    (ha : 0 < a) (hrc : ∀ t, ContinuousWithinAt y (Ici t) t) :
    Monotone F ∧ Monotone G ∧ (∀ t, ContinuousWithinAt F (Ici t) t) ∧
      (∀ t, ContinuousWithinAt G (Ici t) t) ∧ (∀ t, y t - F t + G t ∈ Icc 0 a) := by sorry
