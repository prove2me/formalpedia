-- Prove2me | Theorems.hex_ce.hex_1f.Thm_Gleason_IsFrameFunction_add_rot_of_forall_ge
-- name    : Gleason.IsFrameFunction.add_rot_of_forall_ge
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T12:22:27.702247+00:00
-- url     : https://prove2.me/theorems/ce1f0537-acb6-4dee-8223-5011f6bf831c
-- title:
--   Is Frame Function: add rot of forall ge
-- statement:
--   **The pole identity at a minimum.** If `f` attains its infimum at `r`, then
--   `f s + f (rot r s) = (W − f r) − (W − 3 f r) ⟪r, s⟫²` for every unit `s`.
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/General.lean#L239-L247
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/General.lean#L239-L247

module
public import Definitions.hex_52.hex_14.Def_GleasonFinite_Gleason_Extremal
public import Definitions.hex_fe.hex_37.Def_GleasonFinite_Gleason_General
set_option autoImplicit false
@[expose] public section
public section
open Matrix
open scoped Matrix InnerProductSpace
open Gleason
open Gleason.IsFrameFunction
variable {f : EuclideanSpace ℝ (Fin 3) → ℝ} {W : ℝ} {p : EuclideanSpace ℝ (Fin 3)}

theorem Gleason.IsFrameFunction.add_rot_of_forall_ge (hf : IsFrameFunction ℝ f W) {r : EuclideanSpace ℝ (Fin 3)}
    (hr : ‖r‖ = 1) (hm : ∀ u : EuclideanSpace ℝ (Fin 3), ‖u‖ = 1 → f r ≤ f u) :
    ∀ s : EuclideanSpace ℝ (Fin 3), ‖s‖ = 1 →
      f s + f (rot r s) = (W - f r) - (W - 3 * f r) * latitude r s := by sorry
