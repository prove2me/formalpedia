-- Prove2me | Theorems.hex_c9.hex_d7.Thm_MathLeanVanishingHorizonBoundaryReg_Internal_C1LipschitzAt_prod
-- name    : MathLeanVanishingHorizonBoundaryReg.Internal.C1LipschitzAt.prod
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T16:19:27.429465+00:00
-- url     : https://prove2.me/theorems/c9d76c01-f5a1-512a-9f86-649e48adba34
-- title:
--   C1 Lipschitz At: prod
-- statement:
--   The C1 Lipschitz At construction uses the prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/philipp-svinger/Math_Lean_Palomar_Vanishing-Horizon-Boundary-Reg/blob/b90e5cc8ac0d36dfedd84cbfe517acc58cbc1a4a/MathLeanVanishingHorizonBoundaryReg/Internal/Literature/C1Lipschitz.lean#L70-L86
-- source:
--   https://github.com/philipp-svinger/Math_Lean_Palomar_Vanishing-Horizon-Boundary-Reg/blob/b90e5cc8ac0d36dfedd84cbfe517acc58cbc1a4a/MathLeanVanishingHorizonBoundaryReg/Internal/Literature/C1Lipschitz.lean#L70-L86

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

theorem MathLeanVanishingHorizonBoundaryReg.Internal.C1LipschitzAt.prod {f : E → F} {g : E → G} {x : E}
    (hf : C1LipschitzAt f x) (hg : C1LipschitzAt g x) :
    C1LipschitzAt (fun y ↦ (f y, g y)) x := by sorry
