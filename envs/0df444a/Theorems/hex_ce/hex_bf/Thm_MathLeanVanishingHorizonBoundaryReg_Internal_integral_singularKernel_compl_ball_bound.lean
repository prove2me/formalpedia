-- Prove2me | Theorems.hex_ce.hex_bf.Thm_MathLeanVanishingHorizonBoundaryReg_Internal_integral_singularKernel_compl_ball_bound
-- name    : MathLeanVanishingHorizonBoundaryReg.Internal.integral_singularKernel_compl_ball_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T16:21:26.251657+00:00
-- url     : https://prove2.me/theorems/cebf65d4-8e15-5ede-af79-dfc40858b844
-- title:
--   Internal: integral singular Kernel compl ball bound
-- statement:
--   The radial kernel with order `q > 0` has the expected tail bound outside every ball.
--
--   Source: https://github.com/philipp-svinger/Math_Lean_Palomar_Vanishing-Horizon-Boundary-Reg/blob/b90e5cc8ac0d36dfedd84cbfe517acc58cbc1a4a/MathLeanVanishingHorizonBoundaryReg/Internal/Foundation/MeasureAndIntegrals.lean#L186-L202
-- source:
--   https://github.com/philipp-svinger/Math_Lean_Palomar_Vanishing-Horizon-Boundary-Reg/blob/b90e5cc8ac0d36dfedd84cbfe517acc58cbc1a4a/MathLeanVanishingHorizonBoundaryReg/Internal/Foundation/MeasureAndIntegrals.lean#L186-L202

import Definitions.hex_59.hex_f9.Def_MathLeanVanishingHorizonBoundaryReg_Interface_Definitions
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Definitions.hex_72.hex_c6.Def_MathLeanVanishingHorizonBoundaryReg_Internal_Foundation_MeasureAndIntegrals
set_option autoImplicit true
open Metric MeasureTheory Set
open MathLeanVanishingHorizonBoundaryReg MathLeanVanishingHorizonBoundaryReg.Internal

theorem MathLeanVanishingHorizonBoundaryReg.Internal.integral_singularKernel_compl_ball_bound {d : ℕ} (params : OperatorParameters d)
    (q : ℝ) (hq : 0 < q) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : Ambient d, ∀ r : ℝ, 0 < r →
      ∫ y in (ball x r)ᶜ, Real.rpow (dist x y) (-(d : ℝ) - q) ≤
        C * Real.rpow r (-q) := by sorry
