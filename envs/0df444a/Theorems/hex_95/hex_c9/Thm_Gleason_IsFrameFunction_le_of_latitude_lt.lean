-- Prove2me | Theorems.hex_95.hex_c9.Thm_Gleason_IsFrameFunction_le_of_latitude_lt
-- name    : Gleason.IsFrameFunction.le_of_latitude_lt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T11:37:20.700119+00:00
-- url     : https://prove2.me/theorems/95c975f2-9a9b-44b5-8f3e-adc277beac7c
-- title:
--   Is Frame Function: le of latitude lt
-- statement:
--   **Monotonicity in latitude (CKM §5).** Under the hypotheses of the basic lemma, `f` is
--   monotone in latitude on the northern hemisphere: `latitude p s < latitude p t → f s ≤ f t`.
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/SimpleFrame.lean#L202-L223
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/SimpleFrame.lean#L202-L223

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

theorem Gleason.IsFrameFunction.le_of_latitude_lt (hf : IsFrameFunction ℝ f W) (hp : ‖p‖ = 1)
    (hM : ∀ u : EuclideanSpace ℝ (Fin 3), ‖u‖ = 1 → f u ≤ f p) (hE : ∀ e ∈ equator p, f e = m)
    {s t : EuclideanSpace ℝ (Fin 3)} (hs : s ∈ northern p) (ht : t ∈ northern p)
    (hl : latitude p s < latitude p t) : f s ≤ f t := by sorry
