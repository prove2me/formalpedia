-- Prove2me | Theorems.hex_4c.hex_1d.Thm_MathLeanVanishingHorizonBoundaryReg_Internal_integral_rpow_dist_ball_eq_integral_rpow_norm_ball
-- name    : MathLeanVanishingHorizonBoundaryReg.Internal.integral_rpow_dist_ball_eq_integral_rpow_norm_ball
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T16:20:46.817266+00:00
-- url     : https://prove2.me/theorems/4c1decad-e313-5461-85c5-8b0d10513920
-- title:
--   Internal: integral rpow dist ball eq integral rpow norm ball
-- statement:
--   The Internal construction uses the integral rpow dist ball eq integral rpow norm ball property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/philipp-svinger/Math_Lean_Palomar_Vanishing-Horizon-Boundary-Reg/blob/b90e5cc8ac0d36dfedd84cbfe517acc58cbc1a4a/MathLeanVanishingHorizonBoundaryReg/Internal/Foundation/MeasureAndIntegrals.lean#L34-L47
-- source:
--   https://github.com/philipp-svinger/Math_Lean_Palomar_Vanishing-Horizon-Boundary-Reg/blob/b90e5cc8ac0d36dfedd84cbfe517acc58cbc1a4a/MathLeanVanishingHorizonBoundaryReg/Internal/Foundation/MeasureAndIntegrals.lean#L34-L47

import Definitions.hex_59.hex_f9.Def_MathLeanVanishingHorizonBoundaryReg_Interface_Definitions
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Definitions.hex_72.hex_c6.Def_MathLeanVanishingHorizonBoundaryReg_Internal_Foundation_MeasureAndIntegrals
set_option autoImplicit true
open Metric MeasureTheory Set
open MathLeanVanishingHorizonBoundaryReg MathLeanVanishingHorizonBoundaryReg.Internal

theorem MathLeanVanishingHorizonBoundaryReg.Internal.integral_rpow_dist_ball_eq_integral_rpow_norm_ball {d : ℕ}
    (x : Ambient d) (r β : ℝ) :
    (∫ y in ball x r, Real.rpow (dist x y) β) =
      ∫ y in ball (0 : Ambient d) r, Real.rpow ‖y‖ β := by sorry
