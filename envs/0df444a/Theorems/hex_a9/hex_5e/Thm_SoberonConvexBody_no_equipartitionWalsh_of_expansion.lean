-- Prove2me | Theorems.hex_a9.hex_5e.Thm_SoberonConvexBody_no_equipartitionWalsh_of_expansion
-- name    : SoberonConvexBody.no_equipartitionWalsh_of_expansion
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:13:43.079157+00:00
-- url     : https://prove2.me/theorems/a95e644d-35a8-58a2-b985-4b7c376268a8
-- title:
--   Soberon Convex Body: no equipartition Walsh of expansion
-- statement:
--   Final quantitative contradiction, abstracted from the particular measure.
--   Only the first-order obstruction and a quadratic remainder enter here.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/Main.lean#L33-L74
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/Main.lean#L33-L74

import Mathlib
import Definitions.hex_5d.hex_21.Def_SoberonConvexBody_SupportExpansion
import Definitions.hex_58.hex_ae.Def_SoberonConvexBody_Cells
import Definitions.hex_30.hex_c9.Def_SoberonConvexBody_Main
set_option autoImplicit true
noncomputable section
open SoberonConvexBody
open Set Real MeasureTheory

theorem SoberonConvexBody.no_equipartitionWalsh_of_expansion
    {μ : Measure E4} {tau eps C m : ℝ}
    (heps : eps ≠ 0)
    (_hC : 0 < C) (_hm : 0 < m)
    (hbound : ∀ q : Fin 4 → E4, Tensors.IsONFrame q →
      m ≤ ‖scaledObstruction tau q‖)
    (hexp : ∀ c,
      UnitCfg c →
      (∀ I : Walsh4.Index, I.Nonempty → I.card ≤ 2 →
        walsh μ c I = 0) →
      ∃ q : Fin 4 → E4,
        Tensors.IsONFrame q ∧
        ‖highWalsh μ c - eps • scaledObstruction tau q‖ ≤ C * eps^2)
    (hnum : C * |eps| < m) :
    ∀ c, UnitCfg c → ¬ EquipartitionWalsh μ c := by sorry
