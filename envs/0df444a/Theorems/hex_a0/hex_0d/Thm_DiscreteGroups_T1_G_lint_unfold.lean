-- Prove2me | Theorems.hex_a0.hex_0d.Thm_DiscreteGroups_T1_G_lint_unfold
-- name    : DiscreteGroups.T1.G.lint_unfold
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T12:06:02.565362+00:00
-- url     : https://prove2.me/theorems/a00d3b5f-6ac5-4b63-9c00-dbbdca5d3fc1
-- title:
--   G: lint unfold
-- statement:
--   The G construction uses the lint unfold property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/PiInvariants/CompactSupportTwists/TsumEnormEq.lean#L33-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/PiInvariants/CompactSupportTwists/TsumEnormEq.lean#L33-L42

import Definitions.hex_59.hex_d5.Def_Development_DiscreteGroups_PiInvariants_CompactSupportTwists_PiInvA
import Definitions.hex_fe.hex_28.Def_Development_DiscreteGroups_PiInvariants_CompactSupportTwists_TsumEnormEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory PositivityTheory.Rg.BcB.E1
open scoped ENNReal Pointwise
set_option linter.unusedSimpArgs false
open DiscreteGroups DiscreteGroups.T1 DiscreteGroups.T1.G
variable (X : Ctx)

theorem DiscreteGroups.T1.G.lint_unfold (hb : KerBasic) {φ : X.G → ℂ} (hφ : Tst φ) {f : X.G → ℂ}
    (hinv : ∀ γ : X.Γ, ∀ y, f ((γ : X.G) * y) = f y) (hf : AEStronglyMeasurable f X.ν) (x : X.G) :
    ∑' γ : X.Γ, ∫⁻ y, ‖φ (x⁻¹ * (γ : X.G) * y) * f y‖ₑ ∂X.ν =
      ∫⁻ y, ‖ker X.Γ (fun w => ((‖φ w‖ : ℝ) : ℂ)) x y * f y‖ₑ ∂X.ν := by sorry
