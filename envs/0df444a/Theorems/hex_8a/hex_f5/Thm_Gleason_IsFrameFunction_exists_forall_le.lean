-- Prove2me | Theorems.hex_8a.hex_f5.Thm_Gleason_IsFrameFunction_exists_forall_le
-- name    : Gleason.IsFrameFunction.exists_forall_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T11:45:44.611371+00:00
-- url     : https://prove2.me/theorems/8af5b680-a794-4596-b7a0-e963e2f29b06
-- title:
--   Is Frame Function: exists forall le
-- statement:
--   ★ **Bounded frame functions attain their supremum (CKM §6, Theorem).**
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/Extremal.lean#L362-L591
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/Extremal.lean#L362-L591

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

theorem Gleason.IsFrameFunction.exists_forall_le (hf : IsFrameFunction ℝ f W) {M m : ℝ}
    (hM : ∀ u : EuclideanSpace ℝ (Fin 3), ‖u‖ = 1 → f u ≤ M)
    (hm : ∀ u : EuclideanSpace ℝ (Fin 3), ‖u‖ = 1 → m ≤ f u) :
    ∃ p : EuclideanSpace ℝ (Fin 3), ‖p‖ = 1 ∧
      ∀ u : EuclideanSpace ℝ (Fin 3), ‖u‖ = 1 → f u ≤ f p := by sorry
