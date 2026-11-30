-- Prove2me | Theorems.hex_80.hex_74.Thm_Gleason_symmetrise_le
-- name    : Gleason.symmetrise_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T11:46:52.547959+00:00
-- url     : https://prove2.me/theorems/8074f32a-c5fc-4174-83b3-37f3cf70f661
-- title:
--   Gleason: symmetrise le
-- statement:
--   The Gleason construction uses the symmetrise le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/Extremal.lean#L152-L156
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/Extremal.lean#L152-L156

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
variable {p : EuclideanSpace ℝ (Fin 3)} {g : EuclideanSpace ℝ (Fin 3) → ℝ} {W m M : ℝ}

theorem Gleason.symmetrise_le (hp : ‖p‖ = 1) (hM : ∀ u : EuclideanSpace ℝ (Fin 3), ‖u‖ = 1 → g u ≤ M)
    {s : EuclideanSpace ℝ (Fin 3)} (hs : ‖s‖ = 1) : symmetrise p g s ≤ 2 * M := by sorry
