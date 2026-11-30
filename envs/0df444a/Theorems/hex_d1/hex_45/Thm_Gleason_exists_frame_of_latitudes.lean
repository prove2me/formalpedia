-- Prove2me | Theorems.hex_d1.hex_45.Thm_Gleason_exists_frame_of_latitudes
-- name    : Gleason.exists_frame_of_latitudes
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T10:07:00.6001+00:00
-- url     : https://prove2.me/theorems/d1452040-4f48-46df-a77a-f09644fc9a1b
-- title:
--   Gleason: exists frame of latitudes
-- statement:
--   **A frame with prescribed latitudes.** For `a + b + c = 1`, `a, b, c ≥ 0`, there is a frame
--   `(q₀, q₁, q₂)` in the northern hemisphere of `p` with latitudes `a, b, c`: transport the unit
--   vector `(√a, √b, √c)`, completed to an orthonormal basis, through an orthonormal basis
--   `(p, e₁, e₂)`.
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/SimpleFrame.lean#L233-L274
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/SimpleFrame.lean#L233-L274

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

theorem Gleason.exists_frame_of_latitudes {p : EuclideanSpace ℝ (Fin 3)} (hp : ‖p‖ = 1) {a b c : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (habc : a + b + c = 1) :
    ∃ q : Fin 3 → EuclideanSpace ℝ (Fin 3), Orthonormal ℝ q ∧ (∀ j, q j ∈ northern p) ∧
      latitude p (q 0) = a ∧ latitude p (q 1) = b ∧ latitude p (q 2) = c := by sorry
