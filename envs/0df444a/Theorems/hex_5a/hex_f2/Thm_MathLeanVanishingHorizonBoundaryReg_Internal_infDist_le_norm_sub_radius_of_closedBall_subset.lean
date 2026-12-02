-- Prove2me | Theorems.hex_5a.hex_f2.Thm_MathLeanVanishingHorizonBoundaryReg_Internal_infDist_le_norm_sub_radius_of_closedBall_subset
-- name    : MathLeanVanishingHorizonBoundaryReg.Internal.infDist_le_norm_sub_radius_of_closedBall_subset
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T16:20:42.771164+00:00
-- url     : https://prove2.me/theorems/5af2fb4c-3792-5f7c-b354-27166106f58d
-- title:
--   Internal: inf Dist le norm sub radius of closed Ball subset
-- statement:
--   The Internal construction uses the inf Dist le norm sub radius of closed Ball subset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/philipp-svinger/Math_Lean_Palomar_Vanishing-Horizon-Boundary-Reg/blob/b90e5cc8ac0d36dfedd84cbfe517acc58cbc1a4a/MathLeanVanishingHorizonBoundaryReg/Internal/Foundation/DomainGeometry.lean#L138-L161
-- source:
--   https://github.com/philipp-svinger/Math_Lean_Palomar_Vanishing-Horizon-Boundary-Reg/blob/b90e5cc8ac0d36dfedd84cbfe517acc58cbc1a4a/MathLeanVanishingHorizonBoundaryReg/Internal/Foundation/DomainGeometry.lean#L138-L161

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

theorem MathLeanVanishingHorizonBoundaryReg.Internal.infDist_le_norm_sub_radius_of_closedBall_subset {d : ℕ}
    {s : Set (Ambient d)} {c y : Ambient d} {r : ℝ} (hr : 0 < r)
    (hy : y ∉ ball c r) (hball : closedBall c r ⊆ s) :
    infDist y s ≤ ‖y - c‖ - r := by sorry
