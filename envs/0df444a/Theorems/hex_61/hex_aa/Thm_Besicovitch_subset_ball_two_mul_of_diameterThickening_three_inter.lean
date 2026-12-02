-- Prove2me | Theorems.hex_61.hex_aa.Thm_Besicovitch_subset_ball_two_mul_of_diameterThickening_three_inter
-- name    : Besicovitch.subset_ball_two_mul_of_diameterThickening_three_inter
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:06:28.139849+00:00
-- url     : https://prove2.me/theorems/61aa8776-3a17-5cc3-94a2-8a006b97b12c
-- title:
--   Besicovitch: subset ball two mul of diameter Thickening three inter
-- statement:
--   A hole touching the local continuum is contained in the doubled localization ball.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Rectifiability/BadConvexLocalization.lean#L36-L68
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Rectifiability/BadConvexLocalization.lean#L36-L68

module
public import Definitions.hex_94.hex_ab.Def_Besicovitch_Rectifiability_BadConvexThickening
public import Definitions.hex_6f.hex_f7.Def_Besicovitch_Rectifiability_BadConvexLocalization
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Bornology Set
open Besicovitch
variable {X : Type*} [PseudoMetricSpace X]

theorem Besicovitch.subset_ball_two_mul_of_diameterThickening_three_inter
    {V C : Set X}
    (hV : IsBounded V) {z : X} {rho : ℝ}
    (hz : z ∉ diameterThickening 7 V) (hC : C ⊆ Metric.closedBall z rho)
    (htouch : (diameterThickening 3 V ∩ C).Nonempty) :
    V ⊆ Metric.ball z (2 * rho) := by sorry
