-- Prove2me | Theorems.hex_ba.hex_9c.Thm_MathLeanVanishingHorizonBoundaryReg_Internal_C1LipschitzAt_congr
-- name    : MathLeanVanishingHorizonBoundaryReg.Internal.C1LipschitzAt.congr
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T16:19:25.724635+00:00
-- url     : https://prove2.me/theorems/ba9c4b73-0f92-5af0-8073-0a51224171f1
-- title:
--   C1 Lipschitz At: congr
-- statement:
--   The C1 Lipschitz At construction uses the congr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/philipp-svinger/Math_Lean_Palomar_Vanishing-Horizon-Boundary-Reg/blob/b90e5cc8ac0d36dfedd84cbfe517acc58cbc1a4a/MathLeanVanishingHorizonBoundaryReg/Internal/Literature/C1Lipschitz.lean#L66-L68
-- source:
--   https://github.com/philipp-svinger/Math_Lean_Palomar_Vanishing-Horizon-Boundary-Reg/blob/b90e5cc8ac0d36dfedd84cbfe517acc58cbc1a4a/MathLeanVanishingHorizonBoundaryReg/Internal/Literature/C1Lipschitz.lean#L66-L68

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
variable [NormedSpace ℝ E] [NormedSpace ℝ F] [NormedSpace ℝ G]

theorem MathLeanVanishingHorizonBoundaryReg.Internal.C1LipschitzAt.congr {f g : E → F} {x : E} (hf : C1LipschitzAt f x)
    (h : f =ᶠ[𝓝 x] g) : C1LipschitzAt g x := by sorry
