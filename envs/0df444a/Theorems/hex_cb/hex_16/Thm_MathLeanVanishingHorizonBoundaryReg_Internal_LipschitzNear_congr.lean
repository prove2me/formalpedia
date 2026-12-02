-- Prove2me | Theorems.hex_cb.hex_16.Thm_MathLeanVanishingHorizonBoundaryReg_Internal_LipschitzNear_congr
-- name    : MathLeanVanishingHorizonBoundaryReg.Internal.LipschitzNear.congr
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T16:19:25.760679+00:00
-- url     : https://prove2.me/theorems/cb164721-1c4f-5f5d-ac4d-2c94f62dfcfe
-- title:
--   Lipschitz Near: congr
-- statement:
--   The Lipschitz Near construction uses the congr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/philipp-svinger/Math_Lean_Palomar_Vanishing-Horizon-Boundary-Reg/blob/b90e5cc8ac0d36dfedd84cbfe517acc58cbc1a4a/MathLeanVanishingHorizonBoundaryReg/Internal/Literature/C1Lipschitz.lean#L26-L32
-- source:
--   https://github.com/philipp-svinger/Math_Lean_Palomar_Vanishing-Horizon-Boundary-Reg/blob/b90e5cc8ac0d36dfedd84cbfe517acc58cbc1a4a/MathLeanVanishingHorizonBoundaryReg/Internal/Literature/C1Lipschitz.lean#L26-L32

import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Operator.Prod
import Definitions.hex_1e.hex_50.Def_MathLeanVanishingHorizonBoundaryReg_Internal_Literature_C1Lipschitz
set_option autoImplicit true
open Filter Set Topology
open scoped ContDiff
open MathLeanVanishingHorizonBoundaryReg MathLeanVanishingHorizonBoundaryReg.Internal
variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup G]

theorem MathLeanVanishingHorizonBoundaryReg.Internal.LipschitzNear.congr {f g : E → F} {x : E} (hf : LipschitzNear f x)
    (h : f =ᶠ[𝓝 x] g) : LipschitzNear g x := by sorry
