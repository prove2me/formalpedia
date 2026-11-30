-- Prove2me | Theorems.hex_6b.hex_35.Thm_SoberonConvexBody_highWalsh_quadratic_expansion_robust
-- name    : SoberonConvexBody.highWalsh_quadratic_expansion_robust
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:03:54.06398+00:00
-- url     : https://prove2.me/theorems/6b354441-e142-4dfb-9121-1b4df1891c20
-- title:
--   Soberon Convex Body: high Walsh quadratic expansion robust
-- statement:
--   Robust analytic reduction: if the ten low Walsh coefficients are only
--   `O(eps^2)` rather than exactly zero, the same `eps * L(q) + O(eps^2)` expansion
--   holds for the five high coefficients.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/Geometry.lean#L126-L220
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/Geometry.lean#L126-L220

import Definitions.hex_55.hex_39.Def_SoberonConvexBody_GeometryCore
import Definitions.hex_23.hex_48.Def_SoberonConvexBody_ShellStability
import Definitions.hex_72.hex_73.Def_SoberonConvexBody_RadialLocalization
import Definitions.hex_88.hex_ba.Def_SoberonConvexBody_Geometry
set_option autoImplicit true
noncomputable section
open SoberonConvexBody
open Set Real MeasureTheory
open scoped BigOperators

theorem SoberonConvexBody.highWalsh_quadratic_expansion_robust
    (tau A : ℝ) (hA : 0 ≤ A) :
    ∃ eps0 C : ℝ, 0 < eps0 ∧ 0 < C ∧
      ∀ eps c,
        |eps| < eps0 → UnitCfg c →
        (∀ I : Walsh4.Index, I.Nonempty → I.card ≤ 2 →
          |walsh (radialMeasure tau eps) c I| ≤ A * eps^2) →
        ∃ q : Fin 4 → E4,
          Tensors.IsONFrame q ∧
          ‖highWalsh (radialMeasure tau eps) c -
            eps • scaledObstruction tau q‖ ≤ C * eps^2 := by sorry
