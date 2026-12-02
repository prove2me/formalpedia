-- Prove2me | Theorems.hex_61.hex_85.Thm_MathLeanVanishingHorizonBoundaryReg_Internal_LipschitzNear_prod
-- name    : MathLeanVanishingHorizonBoundaryReg.Internal.LipschitzNear.prod
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T16:19:27.642242+00:00
-- url     : https://prove2.me/theorems/6185656d-0459-5393-9ca8-91ce55dc3756
-- title:
--   Lipschitz Near: prod
-- statement:
--   The Lipschitz Near construction uses the prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/philipp-svinger/Math_Lean_Palomar_Vanishing-Horizon-Boundary-Reg/blob/b90e5cc8ac0d36dfedd84cbfe517acc58cbc1a4a/MathLeanVanishingHorizonBoundaryReg/Internal/Literature/C1Lipschitz.lean#L34-L40
-- source:
--   https://github.com/philipp-svinger/Math_Lean_Palomar_Vanishing-Horizon-Boundary-Reg/blob/b90e5cc8ac0d36dfedd84cbfe517acc58cbc1a4a/MathLeanVanishingHorizonBoundaryReg/Internal/Literature/C1Lipschitz.lean#L34-L40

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

theorem MathLeanVanishingHorizonBoundaryReg.Internal.LipschitzNear.prod {f : E → F} {g : E → G} {x : E}
    (hf : LipschitzNear f x) (hg : LipschitzNear g x) :
    LipschitzNear (fun y ↦ (f y, g y)) x := by sorry
