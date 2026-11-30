-- Prove2me | Theorems.hex_89.hex_99.Thm_SoberonConvexBody_ShellBounds_walsh_quadrilateral_le
-- name    : SoberonConvexBody.ShellBounds.walsh_quadrilateral_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:51:37.351883+00:00
-- url     : https://prove2.me/theorems/899964c6-4eaa-4edd-a8f3-c69c2201f22d
-- title:
--   Shell Bounds: walsh quadrilateral le
-- statement:
--   A four-term Walsh difference is controlled by where both the body and
--   its character can change. No derivative of a sign function is used.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/ShellStability.lean#L107-L177
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/ShellStability.lean#L107-L177

import Definitions.hex_a9.hex_ca.Def_SoberonConvexBody_ShellBounds
import Definitions.hex_23.hex_48.Def_SoberonConvexBody_ShellStability
set_option autoImplicit true
noncomputable section
open SoberonConvexBody
open Set Real MeasureTheory
open scoped BigOperators
open SoberonConvexBody.ShellBounds
open SphereGeometry

theorem SoberonConvexBody.ShellBounds.walsh_quadrilateral_le (A B E : Set E4)
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hE : MeasurableSet E)
    (hAf : volume A ≠ ⊤) (hBf : volume B ≠ ⊤) (hEf : volume E ≠ ⊤)
    (c d : HyperplaneCfg) (I : Walsh4.Index)
    (hsupport : forall x, x ∈ symmDiff A B ->
      Cells.signCharacter c I x ≠ Cells.signCharacter d I x -> x ∈ E) :
    |(walsh (volume.restrict A) c I - walsh (volume.restrict B) c I) -
      (walsh (volume.restrict A) d I - walsh (volume.restrict B) d I)|
      ≤ 2 * volume.real E := by sorry
