-- Prove2me | Theorems.hex_57.hex_a7.Thm_MathLeanVanishingHorizonBoundaryReg_Internal_C1LipschitzAt_smooth_comp
-- name    : MathLeanVanishingHorizonBoundaryReg.Internal.C1LipschitzAt.smooth_comp
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T16:19:30.418165+00:00
-- url     : https://prove2.me/theorems/57a7a882-36dd-52ef-9b29-6ea325b045ee
-- title:
--   C1 Lipschitz At: smooth comp
-- statement:
--   The C1 Lipschitz At construction uses the smooth comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/philipp-svinger/Math_Lean_Palomar_Vanishing-Horizon-Boundary-Reg/blob/b90e5cc8ac0d36dfedd84cbfe517acc58cbc1a4a/MathLeanVanishingHorizonBoundaryReg/Internal/Literature/C1Lipschitz.lean#L110-L112
-- source:
--   https://github.com/philipp-svinger/Math_Lean_Palomar_Vanishing-Horizon-Boundary-Reg/blob/b90e5cc8ac0d36dfedd84cbfe517acc58cbc1a4a/MathLeanVanishingHorizonBoundaryReg/Internal/Literature/C1Lipschitz.lean#L110-L112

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

theorem MathLeanVanishingHorizonBoundaryReg.Internal.C1LipschitzAt.smooth_comp {f : E → F} {g : F → G} {x : E}
    (hg : ContDiff ℝ ∞ g) (hf : C1LipschitzAt f x) : C1LipschitzAt (g ∘ f) x := by sorry
