-- Prove2me | Theorems.hex_b1.hex_cd.Thm_SoberonConvexBody_low_walsh_localization
-- name    : SoberonConvexBody.low_walsh_localization
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:07:22.380654+00:00
-- url     : https://prove2.me/theorems/b1cdd02b-1084-547c-a17c-bb7da3f87f6c
-- title:
--   Soberon Convex Body: low walsh localization
-- statement:
--   Exact localization is the zero-error special case of the robust theorem.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/Geometry.lean#L28-L45
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/Geometry.lean#L28-L45

import Definitions.hex_55.hex_39.Def_SoberonConvexBody_GeometryCore
import Definitions.hex_23.hex_48.Def_SoberonConvexBody_ShellStability
import Definitions.hex_72.hex_73.Def_SoberonConvexBody_RadialLocalization
import Definitions.hex_88.hex_ba.Def_SoberonConvexBody_Geometry
set_option autoImplicit true
noncomputable section
open SoberonConvexBody
open Set Real MeasureTheory
open scoped BigOperators

theorem SoberonConvexBody.low_walsh_localization
    (tau : ℝ) :
    ∃ eps0 C : ℝ, 0 < eps0 ∧ 0 < C ∧
      ∀ eps c,
        |eps| < eps0 → UnitCfg c →
        (∀ I : Walsh4.Index, I.Nonempty → I.card ≤ 2 →
          walsh (radialMeasure tau eps) c I = 0) →
        ∃ q : Fin 4 → E4,
          Tensors.IsONFrame q ∧
          (∀ i, |c.offset i| ≤ C * |eps|) ∧
          (∀ i, ‖c.normal i - q i‖ ≤ C * |eps|) := by sorry
