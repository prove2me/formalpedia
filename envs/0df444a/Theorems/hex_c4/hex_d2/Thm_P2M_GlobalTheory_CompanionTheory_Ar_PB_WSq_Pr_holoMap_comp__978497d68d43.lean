-- Prove2me | Theorems.hex_c4.hex_d2.Thm_P2M_GlobalTheory_CompanionTheory_Ar_PB_WSq_Pr_holoMap_comp__978497d68d43
-- name    : P2M_GlobalTheory_CompanionTheory_Ar_PB_WSq_Pr_holoMap_comp__978497d68d43
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T23:09:54.230679+00:00
-- url     : https://prove2.me/theorems/c4d28509-03c6-5d0f-995e-6d30448a9410
-- title:
--   P2 M Global Theory Companion Theory Ar PB WSq Pr holo Map comp  978497d68d43: P2 M Global Theory Companion Theory Ar PB WSq Pr holo Map comp  978497d68d43
-- statement:
--   The P2 M Global Theory Companion Theory Ar PB WSq Pr holo Map comp  978497d68d43 construction uses the P2 M Global Theory Companion Theory Ar PB WSq Pr holo Map comp  978497d68d43 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/FlagAdjacentRowsAnalytic.lean#L13-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/FlagAdjacentRowsAnalytic.lean#L13-L32

import Mathlib
import Definitions.hex_74.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_PullbackPullback
import Definitions.hex_af.hex_e4.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LogResolutionFunctorialHolomorphic
import Definitions.hex_e9.hex_42.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagAdjacentSwapVarietiesArithmeticStatement
import Definitions.hex_1e.hex_16.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagAdjacentRowsAnalytic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexOrder Classical
open GlobalTheory.CompanionTheory.Ar.PB.WSq
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.WSq GlobalTheory.CompanionTheory.Ar.PB.WSq.Pr

theorem P2M_GlobalTheory_CompanionTheory_Ar_PB_WSq_Pr_holoMap_comp__978497d68d43 {e₁ e₂ e₃ : ℕ} {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] {C : FinHolAtlas e₁ Z} {B : FinHolAtlas e₂ Y} {A : FinHolAtlas e₃ X}
    {g : Z → Y} {f : Y → X} (hg : HoloMap C B g) (hf : HoloMap B A f) : HoloMap C A (f ∘ g) := by sorry

alias «GlobalTheory».«CompanionTheory».«Ar».«PB».«WSq».«Pr».«holoMap_comp'» := P2M_GlobalTheory_CompanionTheory_Ar_PB_WSq_Pr_holoMap_comp__978497d68d43
