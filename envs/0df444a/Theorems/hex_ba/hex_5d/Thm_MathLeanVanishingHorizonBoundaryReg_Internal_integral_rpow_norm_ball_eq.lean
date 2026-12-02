-- Prove2me | Theorems.hex_ba.hex_5d.Thm_MathLeanVanishingHorizonBoundaryReg_Internal_integral_rpow_norm_ball_eq
-- name    : MathLeanVanishingHorizonBoundaryReg.Internal.integral_rpow_norm_ball_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T16:20:49.937345+00:00
-- url     : https://prove2.me/theorems/ba5da6bd-a798-5fa9-9e40-7ce77ee78e9c
-- title:
--   Internal: integral rpow norm ball eq
-- statement:
--   The Internal construction uses the integral rpow norm ball eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/philipp-svinger/Math_Lean_Palomar_Vanishing-Horizon-Boundary-Reg/blob/b90e5cc8ac0d36dfedd84cbfe517acc58cbc1a4a/MathLeanVanishingHorizonBoundaryReg/Internal/Foundation/MeasureAndIntegrals.lean#L49-L93
-- source:
--   https://github.com/philipp-svinger/Math_Lean_Palomar_Vanishing-Horizon-Boundary-Reg/blob/b90e5cc8ac0d36dfedd84cbfe517acc58cbc1a4a/MathLeanVanishingHorizonBoundaryReg/Internal/Foundation/MeasureAndIntegrals.lean#L49-L93

import Definitions.hex_59.hex_f9.Def_MathLeanVanishingHorizonBoundaryReg_Interface_Definitions
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Definitions.hex_72.hex_c6.Def_MathLeanVanishingHorizonBoundaryReg_Internal_Foundation_MeasureAndIntegrals
set_option autoImplicit true
open Metric MeasureTheory Set
open MathLeanVanishingHorizonBoundaryReg MathLeanVanishingHorizonBoundaryReg.Internal

theorem MathLeanVanishingHorizonBoundaryReg.Internal.integral_rpow_norm_ball_eq {d : ℕ} (params : OperatorParameters d)
    (r β : ℝ) (hβ : -(d : ℝ) < β) (hr : 0 < r) :
    (∫ y in ball (0 : Ambient d) r, Real.rpow ‖y‖ β) =
      (d : ℝ) * volume.real (ball (0 : Ambient d) 1) *
        (Real.rpow r ((d : ℝ) + β) / ((d : ℝ) + β)) := by sorry
