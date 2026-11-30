-- Prove2me | Theorems.hex_ac.hex_32.Thm_SoberonConvexBody_Ellipsoid_walsh_ball_eq_sphere
-- name    : SoberonConvexBody.Ellipsoid.walsh_ball_eq_sphere
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:50:49.378415+00:00
-- url     : https://prove2.me/theorems/ac325bf3-cf7d-5d54-a1fd-3c2fdf90dbda
-- title:
--   Ellipsoid: walsh ball eq sphere
-- statement:
--   Exact affine straightening of the ball integral.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/AffineBall.lean#L68-L115
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/AffineBall.lean#L68-L115

import Definitions.hex_48.hex_bd.Def_SoberonConvexBody_EllipsoidExpansion
import Definitions.hex_0a.hex_1b.Def_SoberonConvexBody_PolarGeneral
import Definitions.hex_1a.hex_0e.Def_SoberonConvexBody_AffineBall
set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.Ellipsoid
open Set MeasureTheory
open scoped BigOperators
open Tensors SphereGeometry NearIdentity

theorem SoberonConvexBody.Ellipsoid.walsh_ball_eq_sphere (c : HyperplaneCfg) (q : Fin 4 -> E4)
    (hq : IsONFrame q) (e : E4 ≃ₗ[Real] E4)
    (he : forall x, e x = normalMap hq c.normal x)
    (t : E4) (ht : forall i, t i = c.offset i) (hc : coeffC e t < 1)
    (I : Walsh4.Index) :
    walsh (volume.restrict (Metric.closedBall (0 : E4) 1)) c I =
      (jacobian e / 4) *
        ∫ u : UnitSphere, coordinateCharacter I u * radius e t u ^ 4 ∂sphereVolume := by sorry
