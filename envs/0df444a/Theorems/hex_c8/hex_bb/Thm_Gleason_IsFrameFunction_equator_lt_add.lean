-- Prove2me | Theorems.hex_c8.hex_bb.Thm_Gleason_IsFrameFunction_equator_lt_add
-- name    : Gleason.IsFrameFunction.equator_lt_add
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T11:36:30.548861+00:00
-- url     : https://prove2.me/theorems/c8bb0668-f1cd-42ab-88d4-41f1a3009d1b
-- title:
--   Is Frame Function: equator lt add
-- statement:
--   The approximate form: if `f p > M − ξ` with `M` an upper bound and `f = m` on the equator,
--   then `m − ξ < f u` for every unit `u`.
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/SimpleFrame.lean#L147-L156
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/SimpleFrame.lean#L147-L156

module
public import Definitions.hex_79.hex_df.Def_GleasonFinite_Gleason_Piron
public import Definitions.hex_30.hex_9c.Def_GleasonFinite_Gleason_Warmup
public import Mathlib.Topology.Bases
public import Mathlib.Topology.Order.Basic
public import Definitions.hex_29.hex_85.Def_GleasonFinite_Gleason_SimpleFrame
set_option autoImplicit false
@[expose] public section
public section
open Matrix Real
open scoped Matrix InnerProductSpace
open Gleason
open Gleason.IsFrameFunction
variable {f : EuclideanSpace ℝ (Fin 3) → ℝ} {W m : ℝ} {p : EuclideanSpace ℝ (Fin 3)}

theorem Gleason.IsFrameFunction.equator_lt_add (hf : IsFrameFunction ℝ f W) (hp : ‖p‖ = 1) {M ξ : ℝ}
    (hM : ∀ u : EuclideanSpace ℝ (Fin 3), ‖u‖ = 1 → f u ≤ M) (hpξ : M - ξ < f p)
    (hE : ∀ e ∈ equator p, f e = m) {u : EuclideanSpace ℝ (Fin 3)} (hu : ‖u‖ = 1) :
    m - ξ < f u := by sorry
