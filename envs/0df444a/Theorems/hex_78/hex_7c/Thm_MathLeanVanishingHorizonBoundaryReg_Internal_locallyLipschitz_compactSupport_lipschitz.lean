-- Prove2me | Theorems.hex_78.hex_7c.Thm_MathLeanVanishingHorizonBoundaryReg_Internal_locallyLipschitz_compactSupport_lipschitz
-- name    : MathLeanVanishingHorizonBoundaryReg.Internal.locallyLipschitz_compactSupport_lipschitz
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T16:19:27.597662+00:00
-- url     : https://prove2.me/theorems/787ce63a-7111-5b9d-b974-8ba52c3a5b7e
-- title:
--   Internal: locally Lipschitz compact Support lipschitz
-- statement:
--   A locally Lipschitz function with compact support has a global Lipschitz constant.
--
--   Source: https://github.com/philipp-svinger/Math_Lean_Palomar_Vanishing-Horizon-Boundary-Reg/blob/b90e5cc8ac0d36dfedd84cbfe517acc58cbc1a4a/MathLeanVanishingHorizonBoundaryReg/Internal/Literature/C1Lipschitz.lean#L116-L151
-- source:
--   https://github.com/philipp-svinger/Math_Lean_Palomar_Vanishing-Horizon-Boundary-Reg/blob/b90e5cc8ac0d36dfedd84cbfe517acc58cbc1a4a/MathLeanVanishingHorizonBoundaryReg/Internal/Literature/C1Lipschitz.lean#L116-L151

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
omit [NormedSpace ℝ E] [NormedSpace ℝ F]

theorem MathLeanVanishingHorizonBoundaryReg.Internal.locallyLipschitz_compactSupport_lipschitz [ProperSpace E]
    {f : E → F} (hf : LocallyLipschitz f) (hc : HasCompactSupport f) :
    ∃ K, LipschitzWith K f := by sorry
