-- Prove2me | Theorems.hex_cb.hex_b5.Thm_DiscreteGroups_T1_G_pair_zero
-- name    : DiscreteGroups.T1.G.pair_zero
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T00:27:25.76172+00:00
-- url     : https://prove2.me/theorems/cbb5325d-ddb8-4028-a5df-3595cdb70042
-- title:
--   G: pair zero
-- statement:
--   The G construction uses the pair zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/PiInvariants/CompactSupportTwists/PairZero.lean#L15-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/PiInvariants/CompactSupportTwists/PairZero.lean#L15-L83

import Definitions.hex_fe.hex_28.Def_Development_DiscreteGroups_PiInvariants_CompactSupportTwists_TsumEnormEq
import Definitions.hex_b7.hex_9e.Def_Development_DiscreteGroups_PiInvariants_CompactSupportTwists_PairZero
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
set_option linter.unusedVariables false
open DiscreteGroups DiscreteGroups.T1 DiscreteGroups.T1.G
variable (X : Ctx)

theorem DiscreteGroups.T1.G.pair_zero (hr : X.μ.IsMulRightInvariant) (hb : KerBasic) (hl2 : KernelL2RowsColumns) {φ : X.G → ℂ} (hφ : Tst φ)
    {f : X.G → ℂ} (hinv : ∀ γ : X.Γ, ∀ y, f ((γ : X.G) * y) = f y) (hf : MemLp f 2 X.ν)
    {h : X.G → ℂ} (hh : MemLp h 2 X.ν)
    (hz : ∀ z, ∫ x, starRingEnd ℂ (h x) * f (x * z) ∂X.ν = 0) :
    Integrable (fun x => starRingEnd ℂ (h x) * ∫ y, ker X.Γ φ x y * f y ∂X.ν) X.ν ∧
    ∫ x, starRingEnd ℂ (h x) * ∫ y, ker X.Γ φ x y * f y ∂X.ν ∂X.ν = 0 := by sorry
