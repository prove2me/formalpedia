-- Prove2me | Theorems.hex_bc.hex_b5.Thm_ALCS_small_Phi
-- name    : ALCS.small_Phi
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:15:22.987122+00:00
-- url     : https://prove2.me/theorems/bcb5479f-901e-4daf-ab54-332c567657df
-- title:
--   ALCS: small Phi
-- statement:
--   Consequence of Theorem 1.5: for `ε > 0` there is `η > 0` such that
--   `‖Φ r v‖ < ε` for all `r ∈ [0, η)` and all inputs `v` with `‖v‖ ≤ ‖u‖`.
--
--   Source: https://github.com/frederic-marbach/alcs/blob/bda56576f8b2730b73a55f273511c80fabbe56f4/ALCS/ContinuityLinfty.lean#L38-L52
-- source:
--   https://github.com/frederic-marbach/alcs/blob/bda56576f8b2730b73a55f273511c80fabbe56f4/ALCS/ContinuityLinfty.lean#L38-L52

module
public import Definitions.hex_b3.hex_ec.Def_ALCS_ZeroClass
public import Definitions.hex_dd.hex_f7.Def_ALCS_ContinuityLinfty
set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
variable {𝕜 : Type*} [RCLike 𝕜]
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
variable {U : Type*} [NormedAddCommGroup U] [NormedSpace 𝕜 U]
open ALCS

theorem ALCS.small_Phi [CompleteSpace X] [CompleteSpace U] (S : ALCS 𝕜 X U ∞)
    (u : Lp U ∞ muPlus) (ε : ℝ) (hε : 0 < ε) :
    ∃ η > 0, ∀ r, 0 ≤ r → r < η → ∀ v : Lp U ∞ muPlus, ‖v‖ ≤ ‖u‖ → ‖S.Φ r v‖ < ε := by sorry
