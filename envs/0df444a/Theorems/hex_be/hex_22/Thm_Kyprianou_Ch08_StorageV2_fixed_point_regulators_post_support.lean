-- Prove2me | Theorems.hex_be.hex_22.Thm_Kyprianou_Ch08_StorageV2_fixed_point_regulators_post_support
-- name    : Kyprianou.Ch08.StorageV2.fixed_point_regulators_post_support
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T12:32:06.534584+00:00
-- url     : https://prove2.me/theorems/be2235ce-b1b8-52a8-8539-c2c4d5c4497e
-- title:
--   Two-sided fixed-point Stieltjes regulators charge only their post-state boundaries
-- statement:
--   The Stieltjes measure of each two-sided Skorokhod regulator vanishes away from its own boundary of the post-regulation workload. This applies even at a discontinuity of the input.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Definitions.hex_8f.hex_ef.Def_Kyprianou_Ch08_StorageSkorokhodCore
import Theorems.hex_bd.hex_c5.Thm_Kyprianou_Ch08_StorageV2_fixed_point_regulators_regular
import Theorems.hex_53.hex_c9.Thm_Kyprianou_Ch08_StorageV2_stieltjes_null_on_atomless_right_flat_set
import Mathlib.Tactic.Linarith

set_option autoImplicit false
open MeasureTheory Set Filter Topology Function Kyprianou.Ch08.StorageV2
open Kyprianou.Ch08.StorageV2.DeterministicConstruction
open scoped ENNReal

/-! Adapted from the deterministic atom and local-constancy argument of the
accepted Avram positive-barrier Lean proof (submission
240e94d6-648d-401d-ab3e-e97ea0c4d17d). -/

theorem Kyprianou.Ch08.StorageV2.fixed_point_regulators_post_support (y : ℝ → ℝ) (a : ℝ) (F G : ℝ → ℝ) (h : FP y a F G)
    (ha : 0 < a) (hrc : ∀ t, ContinuousWithinAt y (Ici t) t) :
    ∃ U L : StieltjesFunction ℝ, (⇑U = F) ∧ (⇑L = G) ∧
      U.measure {t : ℝ | y t - F t + G t < a} = 0 ∧
      L.measure {t : ℝ | 0 < y t - F t + G t} = 0 := by sorry
