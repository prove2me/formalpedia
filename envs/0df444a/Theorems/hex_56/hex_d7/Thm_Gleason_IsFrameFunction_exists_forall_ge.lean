-- Prove2me | Theorems.hex_56.hex_d7.Thm_Gleason_IsFrameFunction_exists_forall_ge
-- name    : Gleason.IsFrameFunction.exists_forall_ge
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T12:19:34.164962+00:00
-- url     : https://prove2.me/theorems/56d79737-2fcc-49b5-97f3-7c34d6bbe8d6
-- title:
--   Is Frame Function: exists forall ge
-- statement:
--   **Bounded frame functions attain their infimum.**
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/Extremal.lean#L594-L603
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/Extremal.lean#L594-L603

module
public import Definitions.hex_29.hex_85.Def_GleasonFinite_Gleason_SimpleFrame
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Sequences
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.Analysis.SpecificLimits.Basic
public import Definitions.hex_52.hex_14.Def_GleasonFinite_Gleason_Extremal
set_option autoImplicit false
@[expose] public section
public section
open Matrix Real Filter Topology
open scoped Matrix InnerProductSpace
open Gleason
open Gleason.IsFrameFunction
variable {f : EuclideanSpace ℝ (Fin 3) → ℝ} {W : ℝ}

theorem Gleason.IsFrameFunction.exists_forall_ge (hf : IsFrameFunction ℝ f W) {M m : ℝ}
    (hM : ∀ u : EuclideanSpace ℝ (Fin 3), ‖u‖ = 1 → f u ≤ M)
    (hm : ∀ u : EuclideanSpace ℝ (Fin 3), ‖u‖ = 1 → m ≤ f u) :
    ∃ p : EuclideanSpace ℝ (Fin 3), ‖p‖ = 1 ∧
      ∀ u : EuclideanSpace ℝ (Fin 3), ‖u‖ = 1 → f p ≤ f u := by sorry
