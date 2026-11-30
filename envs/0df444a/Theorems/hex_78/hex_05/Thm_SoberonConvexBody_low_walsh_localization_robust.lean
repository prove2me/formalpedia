-- Prove2me | Theorems.hex_78.hex_05.Thm_SoberonConvexBody_low_walsh_localization_robust
-- name    : SoberonConvexBody.low_walsh_localization_robust
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:03:14.872903+00:00
-- url     : https://prove2.me/theorems/7805f61d-59b2-47a8-9cb9-46535382c41f
-- title:
--   Soberon Convex Body: low walsh localization robust
-- statement:
--   Robust localization by the ten singleton/pair equations.  An
--   `O(eps^2)` error in those equations still forces the hyperplanes to be
--   `O(|eps|)` from a centered orthonormal frame.  This robust form is what is
--   needed after replacing the exact radial model by the convex Wulff body.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/Geometry.lean#L14-L25
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/Geometry.lean#L14-L25

import Definitions.hex_55.hex_39.Def_SoberonConvexBody_GeometryCore
import Definitions.hex_23.hex_48.Def_SoberonConvexBody_ShellStability
import Definitions.hex_72.hex_73.Def_SoberonConvexBody_RadialLocalization
import Definitions.hex_88.hex_ba.Def_SoberonConvexBody_Geometry
set_option autoImplicit true
noncomputable section
open SoberonConvexBody
open Set Real MeasureTheory
open scoped BigOperators

theorem SoberonConvexBody.low_walsh_localization_robust
    (tau A : ℝ) (hA : 0 ≤ A) :
    ∃ eps0 C : ℝ, 0 < eps0 ∧ 0 < C ∧
      ∀ eps c,
        |eps| < eps0 → UnitCfg c →
        (∀ I : Walsh4.Index, I.Nonempty → I.card ≤ 2 →
          |walsh (radialMeasure tau eps) c I| ≤ A * eps^2) →
        ∃ q : Fin 4 → E4,
          Tensors.IsONFrame q ∧
          (∀ i, |c.offset i| ≤ C * |eps|) ∧
          (∀ i, ‖c.normal i - q i‖ ≤ C * |eps|) := by sorry
