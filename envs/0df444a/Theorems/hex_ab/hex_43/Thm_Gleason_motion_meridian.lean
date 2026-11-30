-- Prove2me | Theorems.hex_ab.hex_43.Thm_Gleason_motion_meridian
-- name    : Gleason.motion_meridian
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T12:17:57.337685+00:00
-- url     : https://prove2.me/theorems/ab43db63-6df1-44ae-bfbf-5c03dce15d2a
-- title:
--   Gleason: motion meridian
-- statement:
--   The Gleason construction uses the motion meridian property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/Extremal.lean#L332-L337
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/Extremal.lean#L332-L337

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
variable {p e₀ e₁ q : EuclideanSpace ℝ (Fin 3)}

theorem Gleason.motion_meridian (he : Orthonormal ℝ ![p, e₀, e₁]) (hq : ‖q‖ = 1) (hpq : 0 < ⟪p, q⟫_ℝ)
    (hqp : q ≠ p) :
    motion p e₀ e₁ q (lift p (tangent e₀ e₁ (meridianParam p q : ℂ))) = p := by sorry
