-- Prove2me | Theorems.hex_ae.hex_02.Thm_GlobalTheory_EisM_integrable_tsum_of_summable_norm_integral
-- name    : GlobalTheory.EisM.integrable_tsum_of_summable_norm_integral
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T15:52:00.553128+00:00
-- url     : https://prove2.me/theorems/ae0224a1-b1d6-5269-be8e-855f93136716
-- title:
--   Eis M: integrable tsum of summable norm integral
-- statement:
--   The Eis M construction uses the integrable tsum of summable norm integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/DoubleCosetAdjointOfInvariantWeight.lean#L34-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/DoubleCosetAdjointOfInvariantWeight.lean#L34-L48

import Definitions.hex_37.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PetIPSmulRight
import Definitions.hex_8a.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RepL
import Definitions.hex_c4.hex_0f.Def_CompanionTheory_EightfoldTheory_VariationTheory_AutomorphicForms_Newform
import Definitions.hex_44.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DoubleCosetAdjointOfInvariantWeight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperHalfPlane Complex MeasureTheory CongruenceSubgroup GlobalTheory.EisM UpperTheory.V.Af Filter Topology
open scoped MatrixGroups Real ComplexConjugate Manifold ModularForm
open GlobalTheory GlobalTheory.EisM

theorem GlobalTheory.EisM.integrable_tsum_of_summable_norm_integral {ι Y : Type} [Countable ι]
    [MeasurableSpace Y] (μ : Measure Y) (F : ι → Y → ℂ) (hF : ∀ i, Integrable (F i) μ)
    (hs : Summable fun i => ∫ y, ‖F i y‖ ∂μ) :
    Integrable (fun y => ∑' i, F i y) μ := by sorry
