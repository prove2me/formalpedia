-- Prove2me | Theorems.hex_74.hex_ee.Thm_MathLeanVanishingHorizonBoundaryReg_Internal_exists_exterior_subball_near_boundary
-- name    : MathLeanVanishingHorizonBoundaryReg.Internal.exists_exterior_subball_near_boundary
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T16:21:05.287154+00:00
-- url     : https://prove2.me/theorems/74eeb590-289c-5fc5-bf4b-72c35be6b17b
-- title:
--   Internal: exists exterior subball near boundary
-- statement:
--   At a point whose boundary distance is below the uniform ball radius, a ball of radius one
--   quarter of that distance sits in the exterior and remains within twice that distance of the
--   point.  This quantitative exterior thickness is the geometric input for the reverse Hardy
--   estimate in the zero-extension theorem.
--
--   Source: https://github.com/philipp-svinger/Math_Lean_Palomar_Vanishing-Horizon-Boundary-Reg/blob/b90e5cc8ac0d36dfedd84cbfe517acc58cbc1a4a/MathLeanVanishingHorizonBoundaryReg/Internal/Foundation/DomainGeometry.lean#L239-L290
-- source:
--   https://github.com/philipp-svinger/Math_Lean_Palomar_Vanishing-Horizon-Boundary-Reg/blob/b90e5cc8ac0d36dfedd84cbfe517acc58cbc1a4a/MathLeanVanishingHorizonBoundaryReg/Internal/Foundation/DomainGeometry.lean#L239-L290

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

theorem MathLeanVanishingHorizonBoundaryReg.Internal.exists_exterior_subball_near_boundary {d : ℕ} {params : OperatorParameters d}
    (problem : BoundaryProblem params) {x : Ambient d} (hx : x ∈ problem.domain)
    (hsmall : boundaryDistance problem x < problem.ballRadius) :
    ∃ c : Ambient d,
      ball c (boundaryDistance problem x / 4) ⊆ problem.domainᶜ ∧
      ∀ y ∈ ball c (boundaryDistance problem x / 4),
        dist x y < 2 * boundaryDistance problem x := by sorry
