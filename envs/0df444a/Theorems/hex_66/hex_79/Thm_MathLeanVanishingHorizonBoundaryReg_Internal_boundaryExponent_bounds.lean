-- Prove2me | Theorems.hex_66.hex_79.Thm_MathLeanVanishingHorizonBoundaryReg_Internal_boundaryExponent_bounds
-- name    : MathLeanVanishingHorizonBoundaryReg.Internal.boundaryExponent_bounds
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T16:20:46.404695+00:00
-- url     : https://prove2.me/theorems/6679d720-0344-54c8-a3e9-ed5a7a59d382
-- title:
--   Internal: boundary Exponent bounds
-- statement:
--   The boundary regularity exponent `2s - 1` lies strictly between zero and one.
--
--   Source: https://github.com/philipp-svinger/Math_Lean_Palomar_Vanishing-Horizon-Boundary-Reg/blob/b90e5cc8ac0d36dfedd84cbfe517acc58cbc1a4a/MathLeanVanishingHorizonBoundaryReg/Internal/Foundation/DomainGeometry.lean#L41-L44
-- source:
--   https://github.com/philipp-svinger/Math_Lean_Palomar_Vanishing-Horizon-Boundary-Reg/blob/b90e5cc8ac0d36dfedd84cbfe517acc58cbc1a4a/MathLeanVanishingHorizonBoundaryReg/Internal/Foundation/DomainGeometry.lean#L41-L44

import Definitions.hex_59.hex_f9.Def_MathLeanVanishingHorizonBoundaryReg_Interface_Definitions
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Ring
import Definitions.hex_d0.hex_9d.Def_MathLeanVanishingHorizonBoundaryReg_Internal_Foundation_DomainGeometry
set_option autoImplicit true
open Metric MeasureTheory Set Topology
open scoped InnerProductSpace
open MathLeanVanishingHorizonBoundaryReg MathLeanVanishingHorizonBoundaryReg.Internal

theorem MathLeanVanishingHorizonBoundaryReg.Internal.boundaryExponent_bounds {d : ℕ} (params : OperatorParameters d) :
    0 < boundaryExponent params ∧ boundaryExponent params < 1 := by sorry
