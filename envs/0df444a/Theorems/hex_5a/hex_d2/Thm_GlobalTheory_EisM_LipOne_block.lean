-- Prove2me | Theorems.hex_5a.hex_d2.Thm_GlobalTheory_EisM_LipOne_block
-- name    : GlobalTheory.EisM.LipOne.block
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T16:16:25.020275+00:00
-- url     : https://prove2.me/theorems/5ad2912d-c40f-5bdf-88f1-206939afbc1d
-- title:
--   Lip One: block
-- statement:
--   The Lip One construction uses the block property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/LipschitzWeightOnePeriodicMeanZero.lean#L15-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/LipschitzWeightOnePeriodicMeanZero.lean#L15-L69

import Mathlib
import Definitions.hex_37.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PetIPSmulRight
import Definitions.hex_8a.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RepL
import Definitions.hex_c4.hex_0f.Def_CompanionTheory_EightfoldTheory_VariationTheory_AutomorphicForms_Newform
import Definitions.hex_17.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TendstoSumIccInvResidueCotStatement
import Definitions.hex_3a.hex_74.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SumPeriodicCotEqQExpansionFourierStatement
import Definitions.hex_dd.hex_91.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SummablePeriodicMulInvSubInvFloorStatement
import Definitions.hex_53.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TendstoSumIccPeriodicMulInvFloorDivStatement
import Definitions.hex_f8.hex_00.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LipschitzWeightOnePeriodicMeanZero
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
open GlobalTheory GlobalTheory.EisM GlobalTheory.EisM.LipOne

theorem GlobalTheory.EisM.LipOne.block (L : ℕ) (f : ℤ → ℂ) (N : ℕ) :
    ∑ d ∈ Finset.Ico (-(N * L : ℤ)) ((N + 1) * L), f d =
      ∑ r ∈ Finset.range L, ∑ n ∈ Finset.Icc (-(N:ℤ)) N, f (r + n * L) := by sorry
