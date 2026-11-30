-- Prove2me | Theorems.hex_ab.hex_b6.Thm_SoberonConvexBody_BallLocalization_momentMinimum_le
-- name    : SoberonConvexBody.BallLocalization.momentMinimum_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:00:13.902797+00:00
-- url     : https://prove2.me/theorems/abb6dd89-8c21-587f-82ae-ee7428c77d2d
-- title:
--   Ball Localization: moment Minimum le
-- statement:
--   The Ball Localization construction uses the moment Minimum le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/BallLocalization.lean#L26-L27
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/BallLocalization.lean#L26-L27

import Definitions.hex_88.hex_cd.Def_SoberonConvexBody_BallCompactness
import Definitions.hex_c8.hex_fe.Def_SoberonConvexBody_QuantitativeFrame
import Definitions.hex_32.hex_05.Def_SoberonConvexBody_BallLocalization
set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.BallLocalization
open Set MeasureTheory
open scoped BigOperators
open Tensors SphereGeometry BallLocal BallCompactness

theorem SoberonConvexBody.BallLocalization.momentMinimum_le (I : Walsh4.Index) : momentMinimum ≤ coordinateMoment I := by sorry
