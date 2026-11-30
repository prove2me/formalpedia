-- Prove2me | Theorems.hex_83.hex_95.Thm_SoberonConvexBody_ShellBounds_volume_shellStrips
-- name    : SoberonConvexBody.ShellBounds.volume_shellStrips
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:46:34.362888+00:00
-- url     : https://prove2.me/theorems/8395c3c4-78d8-5aac-b089-82182504c081
-- title:
--   Shell Bounds: volume shell Strips
-- statement:
--   The Shell Bounds construction uses the volume shell Strips property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/ShellBounds.lean#L134-L149
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/ShellBounds.lean#L134-L149

import Definitions.hex_55.hex_39.Def_SoberonConvexBody_GeometryCore
import Definitions.hex_f1.hex_2e.Def_SoberonConvexBody_SphereBounds
import Definitions.hex_a9.hex_ca.Def_SoberonConvexBody_ShellBounds
set_option autoImplicit true
noncomputable section
open SoberonConvexBody
open Set Real MeasureTheory
open scoped BigOperators
open SoberonConvexBody.ShellBounds
open SphereGeometry

theorem SoberonConvexBody.ShellBounds.volume_shellStrips (a b : Real) (ha : 0 ≤ a) (hab : a ≤ b)
    (q : Fin 4 -> E4) (h : Real) :
    volume (shellStrips a b q h) =
      sphereVolume (frameStrips q h) * ENNReal.ofReal ((b-a)/4) := by sorry
