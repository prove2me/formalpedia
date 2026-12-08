-- Prove2me | Theorems.hex_d9.hex_4d.Thm_Noba2018_Periodic_Bridges_classicalAffineScaleGap
-- name    : Noba2018.Periodic.Bridges.classicalAffineScaleGap
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T19:24:08.856839+00:00
-- url     : https://prove2.me/theorems/d94df55f-641a-5f63-be3f-79b6d8380c0f
-- title:
--   Classical barrier candidate gap against the scale at the evaluation reserve
-- statement:
--   Below the barrier use monotonicity of the scale; above the barrier use the derivative cap to make the value gap increasing.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
open Set
noncomputable section
set_option autoImplicit false

theorem Noba2018.Periodic.Bridges.classicalAffineScaleGap (W v : ℝ → ℝ) (c x d e : ℝ)
    (hc : 0 ≤ c) (hcx : c < x) (hd : 0 < d) (hde : d ≤ e)
    (hW0 : ∀ z < 0, W z = 0) (hv0 : ∀ z < 0, v z = 0)
    (hWp : ∀ z ≥ 0, 0 ≤ W z) (hWm : MonotoneOn W (Ici 0))
    (hWc : ContinuousOn W (Icc c x))
    (hDiff : ∀ z ∈ Ioo c x, DifferentiableAt ℝ W z)
    (hD : ∀ z ∈ Ioo c x, deriv W z ≤ e)
    (hV1 : ∀ z ∈ Icc 0 c, v z = W z/d)
    (hV2 : ∀ z ∈ Icc c x, v z = z-c+W c/d) :
    0 ≤ v x-W x/e ∧ ∀ z ≤ x, v z-W z/e ≤ v x-W x/e := by sorry
