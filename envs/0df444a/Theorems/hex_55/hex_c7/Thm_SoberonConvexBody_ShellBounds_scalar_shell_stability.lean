-- Prove2me | Theorems.hex_55.hex_c7.Thm_SoberonConvexBody_ShellBounds_scalar_shell_stability
-- name    : SoberonConvexBody.ShellBounds.scalar_shell_stability
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:50:35.610021+00:00
-- url     : https://prove2.me/theorems/55c7bd28-809d-58e8-afa6-8565d30bb6d8
-- title:
--   Shell Bounds: scalar shell stability
-- statement:
--   One scalar Walsh coefficient satisfies the shell estimate uniformly in
--   its index, including low indices.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/ShellStability.lean#L181-L221
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/ShellStability.lean#L181-L221

import Definitions.hex_a9.hex_ca.Def_SoberonConvexBody_ShellBounds
import Definitions.hex_23.hex_48.Def_SoberonConvexBody_ShellStability
set_option autoImplicit true
noncomputable section
open SoberonConvexBody
open Set Real MeasureTheory
open scoped BigOperators
open SoberonConvexBody.ShellBounds
open SphereGeometry

theorem SoberonConvexBody.ShellBounds.scalar_shell_stability (tau eps B M : Real) (hB : 0 < B) (hM : 0 < M)
    (hsmall : |eps| * B ≤ 1/2)
    (hbound : forall u : E4, norm u = 1 -> |angularPerturbation tau u| ≤ B)
    (c : HyperplaneCfg) (q : Fin 4 -> E4) (hq : Tensors.IsONFrame q)
    (hoff : forall i, |c.offset i| ≤ M*|eps|)
    (hnormal : forall i, norm (c.normal i - q i) ≤ M*|eps|)
    (I : Walsh4.Index) :
    |(walsh (radialMeasure tau eps) c I -
        walsh (volume.restrict (Metric.closedBall (0 : E4) 1)) c I) -
      (walsh (radialMeasure tau eps) ⟨q, fun _ => 0⟩ I -
        walsh (volume.restrict (Metric.closedBall (0 : E4) 1)) ⟨q, fun _ => 0⟩ I)|
      ≤ 1536 * B * M * eps^2 := by sorry
