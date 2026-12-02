-- Prove2me | Theorems.hex_94.hex_13.Thm_MathLeanVanishingHorizonBoundaryReg_Internal_integral_rpow_norm_ball_bound
-- name    : MathLeanVanishingHorizonBoundaryReg.Internal.integral_rpow_norm_ball_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T16:21:29.344799+00:00
-- url     : https://prove2.me/theorems/94136633-2cd2-54fe-884f-ca2152704324
-- title:
--   Internal: integral rpow norm ball bound
-- statement:
--   A radial power whose exponent is above the Euclidean integrability threshold has the expected
--   upper bound on every ball.
--
--   Source: https://github.com/philipp-svinger/Math_Lean_Palomar_Vanishing-Horizon-Boundary-Reg/blob/b90e5cc8ac0d36dfedd84cbfe517acc58cbc1a4a/MathLeanVanishingHorizonBoundaryReg/Internal/Foundation/MeasureAndIntegrals.lean#L97-L116
-- source:
--   https://github.com/philipp-svinger/Math_Lean_Palomar_Vanishing-Horizon-Boundary-Reg/blob/b90e5cc8ac0d36dfedd84cbfe517acc58cbc1a4a/MathLeanVanishingHorizonBoundaryReg/Internal/Foundation/MeasureAndIntegrals.lean#L97-L116

import Definitions.hex_59.hex_f9.Def_MathLeanVanishingHorizonBoundaryReg_Interface_Definitions
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Definitions.hex_72.hex_c6.Def_MathLeanVanishingHorizonBoundaryReg_Internal_Foundation_MeasureAndIntegrals
set_option autoImplicit true
open Metric MeasureTheory Set
open MathLeanVanishingHorizonBoundaryReg MathLeanVanishingHorizonBoundaryReg.Internal

theorem MathLeanVanishingHorizonBoundaryReg.Internal.integral_rpow_norm_ball_bound {d : ℕ} (params : OperatorParameters d)
    (β : ℝ) (hβ : -(d : ℝ) < β) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : Ambient d, ∀ r : ℝ, 0 < r →
      ∫ y in ball x r, Real.rpow (dist x y) β ≤
        C * Real.rpow r ((d : ℝ) + β) := by sorry
