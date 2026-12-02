-- Prove2me | Theorems.hex_c6.hex_db.Thm_MathLeanVanishingHorizonBoundaryReg_Internal_C1LipschitzAt_of_contDiffAt
-- name    : MathLeanVanishingHorizonBoundaryReg.Internal.C1LipschitzAt.of_contDiffAt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T16:19:27.665946+00:00
-- url     : https://prove2.me/theorems/c6db5634-a4fa-587a-ba0c-a44c33aacd7f
-- title:
--   C1 Lipschitz At: of cont Diff At
-- statement:
--   The C1 Lipschitz At construction uses the of cont Diff At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/philipp-svinger/Math_Lean_Palomar_Vanishing-Horizon-Boundary-Reg/blob/b90e5cc8ac0d36dfedd84cbfe517acc58cbc1a4a/MathLeanVanishingHorizonBoundaryReg/Internal/Literature/C1Lipschitz.lean#L62-L64
-- source:
--   https://github.com/philipp-svinger/Math_Lean_Palomar_Vanishing-Horizon-Boundary-Reg/blob/b90e5cc8ac0d36dfedd84cbfe517acc58cbc1a4a/MathLeanVanishingHorizonBoundaryReg/Internal/Literature/C1Lipschitz.lean#L62-L64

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

theorem MathLeanVanishingHorizonBoundaryReg.Internal.C1LipschitzAt.of_contDiffAt {f : E → F} {x : E}
    (hf : ContDiffAt ℝ 2 f x) : C1LipschitzAt f x := by sorry
