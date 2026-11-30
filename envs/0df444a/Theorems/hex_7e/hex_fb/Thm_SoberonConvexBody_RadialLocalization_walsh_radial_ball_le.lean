-- Prove2me | Theorems.hex_7e.hex_fb.Thm_SoberonConvexBody_RadialLocalization_walsh_radial_ball_le
-- name    : SoberonConvexBody.RadialLocalization.walsh_radial_ball_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:03:24.135614+00:00
-- url     : https://prove2.me/theorems/7efbe2ce-092e-487e-8dea-c727d0a0ac7e
-- title:
--   Radial Localization: walsh radial ball le
-- statement:
--   The Radial Localization construction uses the walsh radial ball le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/RadialLocalization.lean#L41-L64
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/RadialLocalization.lean#L41-L64

import Definitions.hex_32.hex_05.Def_SoberonConvexBody_BallLocalization
import Definitions.hex_f2.hex_a7.Def_SoberonConvexBody_Stability
import Definitions.hex_72.hex_73.Def_SoberonConvexBody_RadialLocalization
set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.RadialLocalization
open Set MeasureTheory
open scoped BigOperators
open Tensors SphereGeometry ShellBounds BallLocal

theorem SoberonConvexBody.RadialLocalization.walsh_radial_ball_le (tau eps B : Real) (hB : 0 < B)
    (hsmall : |eps| * B ≤ 1/2)
    (hbound : forall u : E4, norm u=1 -> |angularPerturbation tau u| ≤ B)
    (c : HyperplaneCfg) (I : Walsh4.Index) :
    |walsh (radialMeasure tau eps) c I-walsh ballMeasure c I|
      ≤ 2048*B*|eps| := by sorry
