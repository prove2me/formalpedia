-- Prove2me | Theorems.hex_7c.hex_17.Thm_Gleason_IsFrameFunction_eq_add_mul_latitude
-- name    : Gleason.IsFrameFunction.eq_add_mul_latitude
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T10:08:42.450068+00:00
-- url     : https://prove2.me/theorems/7c1703b1-fd43-4079-ad27-5e62949e8687
-- title:
--   Is Frame Function: eq add mul latitude
-- statement:
--   ★ **The simple-frame-function theorem (CKM §5, Theorem).** If a frame function attains its
--   supremum at `p` and takes the constant value `m` on the equator of `p`, then
--   `f s = m + (f p − m) ⟪p, s⟫²` for every unit `s`.
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/SimpleFrame.lean#L529-L554
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/SimpleFrame.lean#L529-L554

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

theorem Gleason.IsFrameFunction.eq_add_mul_latitude (hf : IsFrameFunction ℝ f W) (hp : ‖p‖ = 1)
    (hM : ∀ u : EuclideanSpace ℝ (Fin 3), ‖u‖ = 1 → f u ≤ f p) (hE : ∀ e ∈ equator p, f e = m) :
    ∀ s : EuclideanSpace ℝ (Fin 3), ‖s‖ = 1 → f s = m + (f p - m) * latitude p s := by sorry
