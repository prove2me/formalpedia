-- Prove2me | Theorems.hex_79.hex_b9.Thm_MathLeanVanishingHorizonBoundaryReg_Internal_LipschitzNear_comp
-- name    : MathLeanVanishingHorizonBoundaryReg.Internal.LipschitzNear.comp
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T16:19:27.497968+00:00
-- url     : https://prove2.me/theorems/79b961f9-ad4e-52af-96cc-462b11b6a930
-- title:
--   Lipschitz Near: comp
-- statement:
--   The Lipschitz Near construction uses the comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/philipp-svinger/Math_Lean_Palomar_Vanishing-Horizon-Boundary-Reg/blob/b90e5cc8ac0d36dfedd84cbfe517acc58cbc1a4a/MathLeanVanishingHorizonBoundaryReg/Internal/Literature/C1Lipschitz.lean#L42-L48
-- source:
--   https://github.com/philipp-svinger/Math_Lean_Palomar_Vanishing-Horizon-Boundary-Reg/blob/b90e5cc8ac0d36dfedd84cbfe517acc58cbc1a4a/MathLeanVanishingHorizonBoundaryReg/Internal/Literature/C1Lipschitz.lean#L42-L48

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

theorem MathLeanVanishingHorizonBoundaryReg.Internal.LipschitzNear.comp {f : E → F} {g : F → G} {x : E}
    (hg : LipschitzNear g (f x)) (hf : LipschitzNear f x)
    (hc : ContinuousAt f x) : LipschitzNear (g ∘ f) x := by sorry
